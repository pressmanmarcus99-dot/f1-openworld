import { mat4Identity, mat4Multiply, mat4RotationZ, mat4Translation } from '../engine/mat4';
import type { GpuMesh } from '../engine/renderer';
import type { Game } from '../game/game';
import { WatchUi, type TvViewModel } from '../ui/watchUi';
import type { ChannelView, WorldClient } from '../net/worldClient';
import type { Racer } from '../game/race';
import { buildCrewMember } from '../world/pitCrew';
import { FOODS, furnitureDef, tvTier } from './catalog';
import { blockedAt, type Placed } from './layout';
import { onFloor, sanitizePlan, type Plan } from './plan';
import { avatarColor, buildAvatar, nearestSeat, projectPoint, seatsFor, type Pose, type Seat } from './avatars';
import type { HomeInfoMsg } from '../net/worldClient';
import { tickBnb } from './bnb';
import { LIVE_BLOCKERS, LIVE_BOUNDS, LIVE_POIS, LIVE_SPAWN, PLAYER_COLOR, POI_REACH, buildFurniture, buildHomeShell, buildLiveExtras, homeSpawn, liveFloor, liveFrame, liveMatrix, liveToWorld, tvPose, type Poi } from './scenes';
import { Wallet, tvTierOf } from './save';
import { VendorShift, ITEMS } from './vendor';
import { Walker } from './walker';
import { contactName, type TakeoutOrder } from '../ui/phone';
import { CameraRig, SHOT_NAMES, TvDirector, shotView, type DirectorMode, type ShotKind } from './tvcam';
import { lerpSnapshot } from '../physics/vehicle';
import { MIN_STAKE } from './odds';
import { BUILDINGS, Crowd, LOTS, TOWN_SPAWN, nearestPoi as nearestTownPoi, shopDef, townBlocked, townPois, type TownPoi } from './town';
import { buildHouse, buildTown } from './townScene';
import { describeNeeds } from './needs';
import { PROPERTY_TYPES } from './catalog';

export type WatchState = 'off' | 'menu' | 'live' | 'home' | 'town';

const EYE = 1.6;
const TV_REACH = 2.4;

/**
 * Watch mode: a bot-only race programme you can watch live from the stands or at home on a TV, bet on, and earn money around.
 * Owns the wallet, the walker, the two scenes and the Watch UI; the Game lends it the renderer and the circuit drawing.
 */
export class WatchMode {
  state: WatchState = 'off';
  readonly wallet: Wallet;
  readonly ui: WatchUi;
  /** The race channel the player is attending (Live) or has on the TV. */
  channelId = '';
  tvChannelId = ''; // '' = follow the live channel; 'bc' = auto-director broadcast
  bettingChannelId = '';
  readonly world: WorldClient;
  private shownFor = '';
  readonly walker = new Walker();
  vendor: VendorShift | null = null;
  tvOn = false;
  private focusIndex = -1; // -1: director's choice
  private viewIndex = 0;
  private voice = false;
  private keys = new Set<string>();
  private meshes: { liveExtras: GpuMesh; person: GpuMesh } | null = null;
  private bnbTimer = 0;
  /** Someone else's home you are visiting (their published plan and furniture), or null at your own. */
  private visit: { address: string; owner: string; plan: Plan; items: Placed[] } | null = null;
  private pose: Pose = 'stand';
  private seat: Seat | null = null;
  private posTimer = 0;
  private avatarMeshes = new Map<string, GpuMesh>();
  private tvDirector = new TvDirector();
  private rig = new CameraRig();
  private tvKey2 = '';
  private takeout: Array<TakeoutOrder & { food: string; mood: number }> = [];
  private homeMeshes: { key: string; shell: GpuMesh; ceiling: GpuMesh } | null = null;
  private furnitureMesh: { key: string; mesh: GpuMesh } | null = null;
  private camCue = { s: -1000 };
  private lastLine = -1;
  private saveTimer = 0;
  /** Prompt text shown for the nearest interaction. */
  prompt = '';
  private savedEnv: { fog: [number, number, number]; sky: [number, number, number]; ground: [number, number, number]; density: number } | null = null;
  onExit: () => void = () => {};
  /** The stadium lobby's Race button: leave Watch mode for the race setup screen. */
  onRace: () => void = () => {};
  private npcs = new Crowd();
  private townMesh: { town: GpuMesh; houses: Map<string, GpuMesh> } | null = null;
  /** Where you reappear in town after leaving a building. */
  private townReturn = { ...TOWN_SPAWN };
  private shiftPay = 1;
  private sleepToast = false;
  private pendingAddressToast = false;

  /** The plan, furniture and TV tier of the home you are in (visiting someone, or your own). */
  private get plan(): Plan {
    return this.visit?.plan ?? this.wallet.plan;
  }
  private get items(): Placed[] {
    return this.visit?.items ?? this.wallet.items;
  }
  private get tvTierNow(): number {
    return this.visit ? tvTierOf(this.visit.items) : this.wallet.tvTier;
  }
  private get homeName(): string {
    return this.visit ? `${this.visit.owner}'s home` : this.wallet.here.name;
  }

  constructor(private readonly game: Game) {
    this.world = game.world;
    this.wallet = new Wallet();
    this.ui = new WatchUi();
    const ui = this.ui;
    ui.wallet = this.wallet;
    this.world.onBetOk = () => this.wallet.save();
    this.world.onBetErr = (stake, err) => {
      this.wallet.add(stake);
      ui.toast(err);
    };
    this.world.onSettled = (r) => {
      if (r.credit > 0) this.wallet.add(r.credit);
      for (const b of r.bets) {
        if (b.result === 'won') this.wallet.data.stats.betWon += b.payout - b.stake;
        else if (b.result === 'lost') this.wallet.data.stats.betLost += b.stake;
      }
      this.wallet.save();
      const won = r.bets.reduce((n, b) => n + (b.result === 'won' ? b.payout : 0), 0);
      ui.toast(r.winner === '' ? 'Race cancelled: stakes refunded' : won > 0 ? `Bet won! +$${won}` : `${r.winner} won. Bet lost.`);
    };
    const ph = ui.phone;
    const applyIdentity = () => {
      ph.setIdentity(this.world.phone, this.world.address, this.world.you.name);
      ph.setInbox(this.world.inbox);
      this.publishResidence();
    };
    this.world.onWelcome = applyIdentity;
    this.world.onHomes = () => {
      ph.setIdentity(this.world.phone, this.world.address, this.world.you.name);
      if (this.pendingAddressToast) {
        this.pendingAddressToast = false;
        this.ui.toast(`Your new home's address: ${this.world.homeAddrs[this.wallet.data.residence] ?? this.world.address}`, 4500);
      }
    };
    applyIdentity();
    this.world.onSms = (m) => {
      ph.addSms(m);
      if (m.from !== this.world.phone && !(ph.isOpen && ph.current === 'thread')) ui.toast(`New message from ${contactName(m.from)}: ${m.body.slice(0, 40)}`, 3500);
    };
    this.world.onSmsErr = (e) => ph.showSmsError(e);
    this.world.onHomeInfo = (h) => this.enterVisit(h);
    this.world.onVisitErr = (e) => ph.setMapsMessage(e);
    this.world.onDir = (homes) => ph.setDirectory(homes);
    this.world.onTv = (t) => this.onSharedTv(t);
    ph.onVisit = (address) => {
      ph.setMapsMessage('Looking up that address…');
      this.world.visit(address);
    };
    ph.onDirectory = () => this.world.directory();
    ph.onSend = (to, body) => this.world.sendText(to, body);
    ph.onOrder = (id) => this.orderTakeout(id);
    ui.onBack = () => this.openTown();
    ui.onRace = () => this.leaveToRace();
    ui.onPanel = (id) => this.panelAction(id);
    ui.onChannelPick = (id) => {
      this.channelId = id;
      this.bettingChannelId = id;
    };
    ui.betting.onChannel = (id) => (this.bettingChannelId = id);
    ui.phoneBetting.onChannel = (id) => (this.bettingChannelId = id);
    ui.onLive = () => {
      this.visit = null;
      this.enter('live');
    };
    ui.onBuyFood = (id) => this.buyFood(id);
    ui.onVendorItem = (i) => this.vendor?.add(i);
    ui.onVendorServe = () => this.serve();
    ui.onVendorClear = () => this.vendor?.clearTray();
    ui.onVendorClose = () => this.endShift();
    ui.onEditorChange = () => {
      this.furnitureMesh = null;
    };
    ui.onEditorClose = () => this.closeEditor();
    ui.onPhoneClose = () => ui.showPhone(false);
    ui.onCloseModal = () => this.closeModals();
    ui.betting.onBet = (id, stake) => this.bet(id, stake);
    ui.phoneBetting.onBet = (id, stake) => this.bet(id, stake);
    window.addEventListener('keydown', (e) => this.keydown(e));
    window.addEventListener('keyup', (e) => this.keys.delete(e.code));
    window.addEventListener('blur', () => this.keys.clear());
  }

  get active(): boolean {
    return this.state !== 'off';
  }

  // ------------------------------------------------------------------ lifecycle
  open(): void {
    this.openTown();
  }

  /** Walk around the open-world town (where the game starts). `at` is where you appear (default: where you last went in somewhere). */
  openTown(at: { x: number; y: number; yaw: number } = this.townReturn): void {
    if (this.tvOn) this.world.tvSay({ watching: false });
    this.restoreEnv();
    this.closeModals();
    this.ui.hideAll();
    this.state = 'town';
    this.visit = null;
    this.pose = 'stand';
    this.seat = null;
    this.tvOn = false;
    this.vendor = null;
    this.keys.clear();
    this.world.setSubs(new Set());
    this.game.extraScale = 1;
    this.walker.x = at.x;
    this.walker.y = at.y;
    this.walker.yaw = at.yaw;
    this.walker.z = 0;
    this.ui.showHud('TOWN', this.helpText('town'));
    this.ui.setRaceBoxVisible(false);
    this.ui.root.classList.remove('hidden');
    this.world.setPlace('town');
    void this.world.connect();
  }

  /** Leave Watch mode for the race setup screen. */
  private leaveToRace(): void {
    this.restoreEnv();
    this.closeModals();
    this.ui.hideAll();
    this.state = 'off';
    this.world.setPlace('');
    this.world.setSubs(new Set());
    this.game.extraScale = 1;
    this.onRace();
  }

  private leaveHome(): void {
    this.closeModals();
    this.visit = null;
    this.openTown(this.townReturn);
  }

  exit(): void {
    this.restoreEnv();
    this.closeModals();
    this.ui.hideAll();
    this.state = 'off';
    this.visit = null;
    this.pose = 'stand';
    this.seat = null;
    this.world.setPlace('');
    this.tvOn = false;
    this.vendor = null;
    this.world.setSubs(new Set());
    this.game.extraScale = 1;
    this.onExit();
  }

  // ------------------------------------------------------------------ channels
  /** Race channel ids the TV can show: every channel, plus the auto-director on a 4K TV. */
  tvChannelList(): string[] {
    const ids = this.world.list().map((v) => v.meta.id);
    if (this.tvTierNow >= 2) ids.push('bc');
    return ids;
  }

  viewOf(id: string): ChannelView | null {
    if (id === 'bc') return this.world.bc ? (this.world.channels.get(this.world.bc.ch) ?? null) : null;
    return this.world.channels.get(id) ?? null;
  }

  /** The race being attended in person (Live) or the default for betting. */
  attended(): ChannelView | null {
    return this.world.channels.get(this.channelId) ?? null;
  }

  private defaultChannel(): string {
    const list = this.world.list();
    return (this.world.bc && this.world.channels.has(this.world.bc.ch) ? this.world.bc.ch : list[0]?.meta.id) ?? '';
  }

  /** Make the game draw this channel's mirrored race (circuit meshes, cars) and return the race. */
  private sync(view: ChannelView): void {
    const g = this.game;
    const race = view.ensureMirror((id) => g.ensureCircuit(id).track);
    const key = `${view.meta.id}:${view.meta.rn}`;
    if (g.race !== race || this.shownFor !== key) {
      g.race = race;
      g.loadCircuit(view.meta.circuit);
      this.shownFor = key;
      this.camCue.s = -1000;
      this.lastLine = -1;
    }
    g.alpha = view.prepare(performance.now());
  }

  enter(mode: 'live' | 'home'): void {
    if (!this.world.live) this.world.useLocal();
    if (!this.world.channels.has(this.channelId)) this.channelId = this.defaultChannel();
    this.bettingChannelId = this.channelId;
    if (this.tvOn) this.world.tvSay({ watching: false });
    this.state = mode;
    this.pose = 'stand';
    this.seat = null;
    this.tvOn = false;
    this.vendor = null;
    this.keys.clear();
    this.ui.hideAll();
    this.ui.setRaceBoxVisible(true);
    this.ui.showHud(mode === 'live' ? 'LIVE · in the stands' : (this.visit ? `VISITING · ${this.homeName}` : `HOME · ${this.wallet.here.name}`), this.helpText(mode));
    this.ui.root.classList.remove('hidden');
    if (mode === 'live') {
      this.restoreEnv();
      this.walker.x = LIVE_SPAWN.x;
      this.walker.y = LIVE_SPAWN.y;
      this.walker.yaw = LIVE_SPAWN.yaw;
      this.walker.z = liveFloor(this.walker.x, this.walker.y);
    } else {
      const sp = homeSpawn(this.plan);
      this.walker.x = sp.x;
      this.walker.y = sp.y;
      this.walker.yaw = sp.yaw;
      this.walker.z = 0;
      this.setIndoorEnv();
    }
    this.world.setPlace(this.desiredPlace());
  }

  /** Which shared place the server should put you in: the stands of a race, or a home with an address you can be visited at. */
  private desiredPlace(): string {
    if (this.state === 'town') return 'town';
    if (this.state === 'live') return `race:${this.channelId}`;
    if (this.state === 'home') {
      if (this.visit) return `home:${this.visit.address}`;
      const a = this.world.homeAddrs[this.wallet.data.here];
      if (a) return `home:${a}`;
    }
    return '';
  }

  /** Publish your residence so people can visit it by address. */
  private publishResidence(): void {
    const d = this.wallet.data;
    this.world.publishHomes(d.props.map((p) => ({ pid: p.pid, residence: p.pid === d.residence, home: { typeId: p.typeId, name: p.name, plan: p.plan, items: p.items.map((i) => ({ kind: i.kind, x: i.x, y: i.y, rot: i.rot })) } })));
  }

  private enterVisit(h: HomeInfoMsg): void {
    const ph = this.ui.phone;
    if (h.own) {
      if (h.pid !== undefined && !this.wallet.goTo(h.pid)) this.wallet.goTo(this.wallet.data.residence);
      this.visit = null;
    } else {
      const plan = sanitizePlan(h.home.plan);
      if (!plan) {
        ph.setMapsMessage('That home could not be opened.');
        return;
      }
      const items: Placed[] = h.home.items
        .filter((i) => furnitureDef(i.kind) && Number.isInteger(i.x) && Number.isInteger(i.y))
        .map((i, n) => ({ id: n + 1, kind: i.kind as Placed['kind'], x: i.x, y: i.y, rot: (((i.rot % 4) + 4) % 4) as 0 | 1 | 2 | 3 }));
      this.visit = { address: h.address, owner: h.owner, plan, items };
    }
    ph.setMapsMessage('');
    this.ui.showPhone(false);
    this.ui.showEditor(false, this.wallet);
    this.enter('home');
    this.ui.toast(h.own ? 'Welcome home.' : `You arrive at ${h.address}. Welcome to ${h.owner}'s home.`, 3500);
  }

  /** The TV in this home changed (someone picked a channel, or people started watching). */
  private onSharedTv(t: { place: string; ch: string; watchers: number }): void {
    if (t.place !== this.desiredPlace()) return;
    if (this.tvOn && t.ch && t.ch !== this.tvChannelId && this.tvChannelList().includes(t.ch)) {
      this.tvChannelId = t.ch;
      this.focusIndex = -1;
      this.ui.flickChannel();
    }
  }

  private helpText(mode: 'live' | 'home' | 'town'): string {
    if (mode === 'town') return 'W/S walk · A/D strafe · ←/→ turn · Shift run · E enter or use · P phone';
    return mode === 'live'
      ? 'W/S walk · A/D strafe · ←/→ turn · Shift run · F sit/stand · E interact · B bet · P phone · Esc menu'
      : 'W/S walk · A/D strafe · ←/→ turn · F sit/lie · E use TV · P phone · Tab home editor · Esc menu';
  }

  private setIndoorEnv(): void {
    const e = this.game.renderer.env;
    if (!this.savedEnv) this.savedEnv = { fog: [...e.fogColor], sky: [...e.skyAmbient], ground: [...e.groundAmbient], density: e.fogDensity };
    e.fogColor = [0.08, 0.09, 0.12];
    e.skyAmbient = [0.62, 0.6, 0.56];
    e.groundAmbient = [0.4, 0.37, 0.33];
    e.fogDensity = 0.004;
  }

  private restoreEnv(): void {
    if (!this.savedEnv) return;
    const e = this.game.renderer.env;
    e.fogColor = this.savedEnv.fog;
    e.skyAmbient = this.savedEnv.sky;
    e.groundAmbient = this.savedEnv.ground;
    e.fogDensity = this.savedEnv.density;
    this.savedEnv = null;
  }

  // ------------------------------------------------------------------ economy actions
  /** Place a bet on the race channel shown in the betting panel. Money is taken now and refunded if the server refuses. */
  bet(runnerId: number, stake: number): string | null {
    const v = this.viewOf(this.bettingChannelId || this.channelId);
    if (!v) return 'No race.';
    stake = Math.floor(stake);
    if (!Number.isFinite(stake) || stake < MIN_STAKE) return `Minimum bet is $${MIN_STAKE}`;
    if (stake > this.wallet.money) return 'Not enough money';
    if (!v.open) return 'Betting is closed';
    const balance = this.wallet.money;
    this.wallet.add(-stake);
    this.world.bet(v.meta.id, runnerId, stake, balance);
    return null;
  }

  /** Order takeout on the phone: you pay now, it arrives after a short delivery and then you eat it. */
  private orderTakeout(id: string): string {
    const f = FOODS.find((x) => x.id === id);
    if (!f) return '';
    if (!this.wallet.add(-f.price)) return 'Not enough money.';
    const now = Date.now();
    const wait = 12_000 + Math.floor(Math.random() * 8000);
    this.takeout.push({ name: f.name, food: f.id, mood: f.mood, placedAt: now, readyAt: now + wait });
    return `Ordered ${f.name}. Arriving in about ${Math.round(wait / 1000)} s.`;
  }

  private tickTakeout(): void {
    const now = Date.now();
    for (const o of [...this.takeout]) {
      if (o.readyAt > now) continue;
      this.takeout.splice(this.takeout.indexOf(o), 1);
      this.wallet.eat(o.mood, FOODS.find((x) => x.id === o.food)?.fill ?? 0);
      this.ui.toast(`Your ${o.name} arrived. Mood +${o.mood}.`, 3000);
    }
    if (this.ui.phoneOpen) this.ui.phone.setTakeout(FOODS, this.wallet.money, this.takeout, now);
  }

  private buyFood(id: string): string {
    const f = FOODS.find((x) => x.id === id);
    if (!f) return '';
    if (!this.wallet.add(-f.price)) return 'Not enough money.';
    this.wallet.eat(f.mood, f.fill);
    return `You enjoy the ${f.name}. Mood +${f.mood}, fullness +${f.fill}.`;
  }

  private startShift(pay = 1): void {
    this.shiftPay = pay;
    this.vendor = new VendorShift((Date.now() & 0xffff) + 1);
    this.ui.showVendor(true);
    this.ui.renderVendor(this.vendor);
  }

  private serve(): void {
    const v = this.vendor;
    if (!v) return;
    const pay = v.serve();
    if (pay > 0) this.ui.toast(`+$${pay}`);
    else if (v.orders.length) this.ui.toast('Wrong order!');
  }

  private endShift(): void {
    const v = this.vendor;
    if (v) {
      const pay = Math.round(v.earned * this.shiftPay);
      if (pay > 0) this.wallet.add(pay);
      this.wallet.data.stats.vendorEarned += pay;
      this.wallet.data.stats.shifts++;
      this.wallet.save();
      this.ui.toast(`Shift paid: $${pay}`);
      this.shiftPay = 1;
    }
    this.vendor = null;
    this.ui.showVendor(false);
  }

  // ------------------------------------------------------------------ input
  private closeModals(): void {
    if (this.vendor && !this.vendor.done) this.endShift(); // quitting a shift early still pays what was earned
    this.ui.hidePanel();
    this.ui.showBetting(false);
    this.ui.showFood(false, this.wallet);
    this.ui.showVendor(false);
    this.ui.showPhone(false);
    if (this.ui.editorOpen) this.ui.showEditor(false, this.wallet);
    this.ui.showTv(false);
    this.tvOn = false;
  }

  private closeEditor(): void {
    this.ui.showEditor(false, this.wallet);
    this.furnitureMesh = null;
    // After building or switching property the player may be standing inside a new wall or off the floor.
    this.publishResidence();
    const plan = this.plan;
    if (this.state === 'home' && (!onFloor(plan, this.walker.x, this.walker.y) || blockedAt(plan, this.items, this.walker.x, this.walker.y, 0.28))) {
      const sp = homeSpawn(plan);
      this.walker.x = sp.x;
      this.walker.y = sp.y;
      this.walker.yaw = sp.yaw;
    }
  }

  private keydown(e: KeyboardEvent): void {
    if (!this.active) return;
    const t = e.target as HTMLElement | null;
    if (t && t.tagName === 'INPUT') return;
    if (this.state === 'menu') {
      if (e.code === 'Escape') this.openTown();
      return;
    }
    e.stopPropagation();
    this.keys.add(e.code);
    if (e.repeat) return;
    const ui = this.ui;
    if (ui.editorOpen) {
      if (ui.editorKey(e.code)) e.preventDefault();
      return;
    }
    if (ui.phoneOpen) {
      if (e.code === 'Escape' || e.code === 'KeyP') {
        if (this.tvOn) ui.showPhone(false);
        else this.closeModals();
      }
      return;
    }
    if (this.tvOn) return this.tvKey(e);
    if (ui.vendorOpen) return this.vendorKey(e);
    if (ui.bettingOpen || ui.foodOpen || ui.panelOpen) {
      if (e.code === 'Escape' || e.code === 'KeyE' || e.code === 'KeyB') this.closeModals();
      return;
    }
    switch (e.code) {
      case 'Escape':
        if (this.state === 'town') break;
        if (this.state === 'home') {
          this.leaveHome();
          break;
        }
        this.restoreEnv();
        this.state = 'menu';
        this.ui.showMenu(this.wallet);
        break;
      case 'KeyE':
        this.interact();
        break;
      case 'KeyB':
        if (this.state === 'live') ui.showBetting(true);
        break;
      case 'KeyP':
        ui.showPhone(true);
        break;
      case 'KeyF':
        this.toggleSeat();
        break;
      case 'Tab':
        e.preventDefault();
        if (this.state === 'home') {
          if (this.visit) ui.toast(`This is ${this.visit.owner}'s home: you can only decorate your own.`);
          else ui.showEditor(true, this.wallet);
        }
        break;
    }
  }

  private vendorKey(e: KeyboardEvent): void {
    const v = this.vendor;
    if (!v) return;
    if (e.code === 'Escape') return this.closeModals();
    const n = Number(e.code.replace('Digit', ''));
    if (n >= 1 && n <= ITEMS.length) v.add(ITEMS[n - 1]);
    else if (e.code === 'Enter') this.serve();
    else if (e.code === 'Backspace') v.clearTray();
  }

  private tvKey(e: KeyboardEvent): void {
    const tier = tvTier(this.tvTierNow);
    const chans = this.tvChannelList();
    const at = Math.max(0, chans.indexOf(this.tvChannelId));
    const setChannel = (i: number) => {
      this.tvChannelId = chans[(i + chans.length) % chans.length];
      this.world.tvSay({ ch: this.tvChannelId });
      this.focusIndex = -1;
      this.ui.flickChannel();
    };
    switch (e.code) {
      case 'Escape':
        this.ui.showTv(false);
        this.tvOn = false;
        this.world.tvSay({ watching: false });
        break;
      case 'KeyP':
        this.ui.showPhone(true);
        break;
      case 'ArrowUp':
        setChannel(at + 1);
        break;
      case 'ArrowDown':
        setChannel(at - 1);
        break;
      case 'KeyC':
        this.viewIndex = (this.viewIndex + 1) % tier.channels.length;
        this.ui.flickChannel();
        break;
      case 'ArrowLeft':
      case 'ArrowRight': {
        const v = this.viewOf(this.tvChannelId);
        if (!v?.mirror) break;
        const st = v.mirror.standings();
        const cur = this.focusIndex < 0 ? Math.max(0, st.indexOf(v.director.current ?? st[0])) : this.focusIndex;
        this.focusIndex = (cur + (e.code === 'ArrowRight' ? 1 : st.length - 1)) % st.length;
        break;
      }
      case 'KeyV':
        this.voice = !this.voice;
        break;
      default: {
        const d = Number(e.code.replace('Digit', ''));
        if (d >= 1 && d <= chans.length) setChannel(d - 1);
      }
    }
  }

  // ------------------------------------------------------------------ interaction
  /** F: sit down on the nearest couch/chair/bed (home) or on the stands (live); F again stands up. */
  private toggleSeat(): void {
    if (this.pose !== 'stand') {
      this.standUp();
      return;
    }
    const taken = this.world.crowd;
    if (this.state === 'home') {
      const seat = nearestSeat(seatsFor(this.items), this.walker.x, this.walker.y, taken);
      if (!seat) return this.ui.toast('Walk up to a sofa, chair or bed and press F.');
      this.seat = seat;
      this.pose = seat.pose;
      this.walker.x = seat.x;
      this.walker.y = seat.y;
      this.walker.z = seat.z;
      this.walker.yaw = seat.yaw;
    } else if (this.state === 'live') {
      const y = this.walker.y;
      if (y < 1.3 || y > 20.2) return this.ui.toast('Walk onto the stand tiers to sit and watch the race.');
      this.pose = 'sit';
      this.seat = null;
      this.walker.yaw = -Math.PI / 2; // facing the track
    }
    this.ui.toast(this.pose === 'lie' ? 'You lie down. Move or press F to get up.' : 'You sit down. Move or press F to stand.', 1800);
  }

  private standUp(): void {
    const s = this.seat;
    if (s) {
      // Step out in front of the seat (or onto the nearest free spot).
      for (const [d, a] of [[0.7, 0], [0.7, 1.2], [0.7, -1.2], [0.4, 0], [0, 0]] as const) {
        const x = s.x + Math.cos(s.yaw + a) * d;
        const y = s.y + Math.sin(s.yaw + a) * d;
        if (!blockedAt(this.plan, this.items, x, y, 0.28) || d === 0) {
          this.walker.x = x;
          this.walker.y = y;
          break;
        }
      }
      this.walker.z = 0;
    }
    this.pose = 'stand';
    this.seat = null;
  }

  private nearestPoi(): Poi | null {
    let best: Poi | null = null;
    let bd = POI_REACH;
    for (const p of LIVE_POIS) {
      const d = Math.hypot(p.x - this.walker.x, p.y - this.walker.y);
      if (d < bd) {
        bd = d;
        best = p;
      }
    }
    return best;
  }

  private nearestTv() {
    for (const it of this.items) {
      const def = furnitureDef(it.kind);
      if (def?.tv === undefined) continue;
      const p = tvPose(it);
      const dx = this.walker.x - p.x;
      const dy = this.walker.y - p.y;
      const d = Math.hypot(dx, dy);
      // In front of the screen (the side it faces).
      if (d < TV_REACH && dx * p.faceX + dy * p.faceY > -0.3) return it;
    }
    return null;
  }

  private lotsInUse(): number[] {
    return this.wallet.data.props.map((_, i) => i);
  }

  private townPoiNear(): TownPoi | null {
    return nearestTownPoi(townPois(this.lotsInUse()), this.walker.x, this.walker.y);
  }

  /** E in town: go through the door you are standing at. */
  private interactTown(): void {
    const p = this.townPoiNear();
    if (!p) return;
    if (p.kind === 'house') {
      const prop = this.wallet.data.props[p.lot ?? -1];
      if (!prop) return;
      const l = LOTS[p.lot!];
      this.townReturn = { x: l.door.x, y: l.door.y + 0.6, yaw: Math.PI / 2 };
      this.wallet.goTo(prop.pid);
      this.visit = null;
      this.enter('home');
      return;
    }
    const q = BUILDINGS.find((b) => b.id === p.id);
    if (!q) return;
    this.townReturn = { x: q.door.x, y: q.door.y - 0.4, yaw: -Math.PI / 2 };
    if (q.kind === 'stadium') {
      this.state = 'menu';
      this.world.setPlace('');
      this.ui.showMenu(this.wallet);
    } else this.showPlace(q.id);
  }

  /** Open the panel for a shop, the realty office, the arena or the sports center. */
  private showPlace(id: string): void {
    const q = BUILDINGS.find((b) => b.id === id);
    if (!q) return;
    const w = this.wallet;
    const fmt = (n: number) => `$${Math.floor(n).toLocaleString('en-US')}`;
    const status = `Balance ${fmt(w.money)}  ·  Fullness ${Math.round(w.data.hunger)}%  ·  Energy ${Math.round(w.data.energy)}%`;
    if (q.kind === 'shop') {
      const def = shopDef(q.id);
      if (!def) return;
      const foods = def.foods.map((f) => FOODS.find((x) => x.id === f)).filter((f): f is NonNullable<typeof f> => !!f);
      this.ui.showPanel({
        id: `shop:${q.id}`,
        title: q.label.toUpperCase(),
        lines: [def.blurb, status],
        buttons: [
          ...foods.map((f) => ({ id: `buy:${f.id}`, label: `${f.name}  ·  ${fmt(f.price)}  ·  fills ${f.fill}%`, disabled: w.money < f.price })),
          { id: 'work', label: `WORK A SHIFT  ·  serve customers for money (${def.pay}× pay)`, cls: 'go' as const },
          { id: 'close', label: 'Leave' },
        ],
      });
    } else if (q.kind === 'realty') {
      const owned = w.data.props.length;
      this.ui.showPanel({
        id: 'realty',
        title: 'REALTY OFFICE',
        lines: [owned ? `You own ${owned} propert${owned === 1 ? 'y' : 'ies'}. Each one gets its own address and a lot on Apex Street.` : 'You do not own a home yet. Buy one: it gets its own address, and you can sleep, decorate and host visitors there.', status],
        buttons: [
          ...PROPERTY_TYPES.map((t) => ({ id: `buy:${t.id}`, label: `${t.name}  ·  ${fmt(t.price)}  ·  ${t.blurb}`, disabled: w.money < t.price || owned >= LOTS.length })),
          { id: 'close', label: 'Leave' },
        ],
      });
    } else this.placeHook(q.id, status);
  }

  /** Arena and sports center panels are filled in by later stages. */
  private placeHook(id: string, status: string): void {
    this.ui.showPanel({ id, title: id.toUpperCase(), lines: ['Coming soon.', status], buttons: [{ id: 'close', label: 'Leave' }] });
  }

  private panelAction(id: string): void {
    const kind = this.ui.panelKind;
    const w = this.wallet;
    if (id === 'close') return this.ui.hidePanel();
    if (kind.startsWith('shop:')) {
      const shop = shopDef(kind.slice(5));
      if (id === 'work') {
        this.ui.hidePanel();
        this.startShift(shop?.pay ?? 1);
      } else if (id.startsWith('buy:')) {
        const msg = this.buyFood(id.slice(4));
        this.ui.toast(msg);
        this.showPlace(kind.slice(5));
      }
    } else if (kind === 'realty' && id.startsWith('buy:')) {
      const pid = w.buyProperty(id.slice(4));
      if (pid === null) return void this.ui.toast('You cannot afford that.');
      this.pendingAddressToast = true;
      this.publishResidence();
      this.ui.toast('Congratulations on your new property! Its address is being registered…', 3500);
      this.showPlace('realty');
    } else this.panelHook(kind, id);
  }

  private panelHook(_kind: string, _id: string): void {
    /* later stages */
  }

  private interact(): void {
    if (this.state === 'town') return this.interactTown();
    if (this.state === 'live') {
      const p = this.nearestPoi();
      if (!p) return;
      if (p.kind === 'bet') this.ui.showBetting(true);
      else if (p.kind === 'food') this.ui.showFood(true, this.wallet);
      else this.startShift(1);
    } else if (this.state === 'home') {
      if (this.nearestTv()) {
        this.tvOn = true;
        this.viewIndex = Math.min(this.viewIndex, tvTier(this.tvTierNow).channels.length - 1);
        this.focusIndex = -1;
        const chans = this.tvChannelList();
        if (!chans.includes(this.tvChannelId)) this.tvChannelId = chans.includes('bc') ? 'bc' : this.channelId;
        const share = this.world.tvShare;
        if (share.place === this.desiredPlace() && share.watchers > 0 && chans.includes(share.ch)) this.tvChannelId = share.ch;
        this.world.tvSay({ ch: this.tvChannelId, watching: true });
        this.ui.showTv(true);
        this.ui.flickChannel();
      } else this.ui.toast(this.tvTierNow < 0 ? 'You need a TV: buy one in the home editor (Tab).' : 'Walk up to the TV and press E.');
    }
  }

  // ------------------------------------------------------------------ per frame
  update(dt: number): void {
    const ui = this.ui;
    this.world.tick(dt);
    if (!this.world.channels.has(this.channelId)) this.channelId = this.defaultChannel();
    if (!this.world.channels.has(this.bettingChannelId)) this.bettingChannelId = this.channelId;
    const subs = new Set<string>();
    if (this.channelId) subs.add(this.channelId);
    if (ui.bettingOpen || ui.phoneOpen) subs.add(this.bettingChannelId);
    if (this.tvOn) subs.add(this.tvChannelId || this.channelId);
    this.world.setSubs(subs);
    if (this.state === 'menu') {
      ui.refreshMenu(this.wallet, this.world, this.channelId);
      return;
    }
    this.tickTakeout();
    // Needs: awake you get hungry and tired; asleep in a bed you recover.
    if (this.state === 'home' && this.pose === 'lie') {
      this.wallet.tickSleep(dt, 1.2);
      if (this.wallet.data.energy >= 99.5 && !this.sleepToast) {
        this.sleepToast = true;
        ui.toast('You feel fully rested.', 2500);
      }
    } else {
      this.wallet.tickNeeds(dt);
      if (this.wallet.data.energy < 95) this.sleepToast = false;
    }
    if (this.state === 'town') this.npcs.step(dt);
    this.bnbTimer += dt;
    if (this.bnbTimer > 1) {
      this.bnbTimer = 0;
      const got = tickBnb(this.wallet);
      if (got > 0) ui.toast(`Earth B&B: a guest paid $${Math.floor(got).toLocaleString('en-US')}. Collect it in the editor (Tab → Properties).`);
    }
    this.saveTimer += dt;
    if (this.saveTimer > 5) {
      this.saveTimer = 0;
      this.wallet.save();
    }
    if (this.vendor) {
      this.vendor.tick(dt);
      ui.renderVendor(this.vendor);
    }
    const blockedUi = ui.modalOpen;
    const k = this.keys;
    const inp = {
      forward: blockedUi ? 0 : (k.has('KeyW') || k.has('ArrowUp') ? 1 : 0) - (k.has('KeyS') || k.has('ArrowDown') ? 1 : 0),
      strafe: blockedUi ? 0 : (k.has('KeyD') ? 1 : 0) - (k.has('KeyA') ? 1 : 0),
      turn: blockedUi ? 0 : (k.has('ArrowRight') ? 1 : 0) - (k.has('ArrowLeft') ? 1 : 0),
      run: k.has('ShiftLeft') || k.has('ShiftRight'),
    };
    // Sitting or lying: walking keys get you up; turning your head is allowed (not while lying).
    if (this.pose !== 'stand' && !blockedUi) {
      if (inp.forward || inp.strafe) this.standUp();
      else if (this.pose === 'sit' && inp.turn) this.walker.yaw += inp.turn * dt * 1.6;
      inp.forward = 0;
      inp.strafe = 0;
      inp.turn = 0;
    }
    // Arrow up/down walk, so they only walk when no TV is open (guarded by blockedUi).
    if (this.pose !== 'stand') {
      this.prompt = this.pose === 'lie' && this.state === 'home' ? `Zzz · energy ${Math.round(this.wallet.data.energy)}% · F to wake up` : 'F · stand up';
    } else if (this.state === 'town') {
      this.walker.step(dt, inp, (x, y) => townBlocked(x, y));
      const p = this.townPoiNear();
      const q = p?.kind === 'building' ? BUILDINGS.find((b) => b.id === p.id) : null;
      this.prompt = p ? (p.kind === 'house' ? `E · go into your house (${this.world.homeAddrs[this.wallet.data.props[p.lot ?? 0]?.pid ?? -1] ?? 'registering address…'})` : `E · enter ${q?.label ?? p.label}`) : '';
    } else if (this.state === 'live') {
      this.walker.step(dt, inp, (x, y) => this.liveBlocked(x, y));
      const target = liveFloor(this.walker.x, this.walker.y);
      this.walker.z += (target - this.walker.z) * Math.min(1, dt * 12);
      const p = this.nearestPoi();
      this.prompt = p ? `E · ${p.label}` : this.walker.y > 20 ? 'Walk to a stall (E)  ·  B opens the betting list' : this.walker.y > 1.3 ? 'F · sit on the stand' : '';
    } else {
      const plan = this.plan;
      const items = this.items;
      this.walker.step(dt, inp, (x, y) => blockedAt(plan, items, x, y, 0.28));
      const tv = this.nearestTv();
      const share = this.world.tvShare;
      const party = share.place === this.desiredPlace() && share.watchers > 0;
      const near = nearestSeat(seatsFor(items), this.walker.x, this.walker.y, this.world.crowd);
      this.prompt = tv ? (party ? `E · join the watch party (${share.watchers} watching)` : `E · watch TV (${tvTier(this.tvTierNow).name})`) : near ? `F · ${near.pose === 'lie' ? 'lie down' : 'sit'} (${near.label})` : '';
    }
    this.world.setPlace(this.desiredPlace());
    this.posTimer += dt;
    if (this.posTimer > 0.125 && (this.state === 'live' || this.state === 'home' || this.state === 'town')) {
      this.posTimer = 0;
      this.world.sendPos({ x: this.walker.x, y: this.walker.y, z: this.walker.z, yaw: this.walker.yaw, pose: this.pose });
    }
    ui.setPrompt(blockedUi ? '' : this.prompt);
    const here = this.attended();
    if (here && this.state !== 'town') ui.updateHud(this.wallet, here);
    else ui.updateTownHud(this.wallet, describeNeeds(this.wallet.needs));
    const bv = this.viewOf(this.bettingChannelId);
    if (ui.bettingOpen) ui.betting.update(bv, this.wallet, this.world.list(), this.bettingChannelId);
    if (ui.phoneOpen) ui.phoneBetting.update(bv, this.wallet, this.world.list(), this.bettingChannelId);
    if (ui.editorOpen) {
      const bal = document.getElementById('w-ed-balance');
      if (bal) bal.textContent = `Balance $${Math.floor(this.wallet.money).toLocaleString('en-US')}  ·  ${this.wallet.here.name}`;
    }
  }

  private liveBlocked(x: number, y: number): boolean {
    if (x < LIVE_BOUNDS.x0 || x > LIVE_BOUNDS.x1 || y < LIVE_BOUNDS.y0 || y > LIVE_BOUNDS.y1) return true;
    for (const b of LIVE_BLOCKERS) if (x > b.x0 && x < b.x1 && y > b.y0 && y < b.y1) return true;
    return false;
  }

  // ------------------------------------------------------------------ rendering
  private ensureMeshes(): { liveExtras: GpuMesh; person: GpuMesh } {
    if (!this.meshes) {
      const r = this.game.renderer;
      this.meshes = { liveExtras: r.createMesh(buildLiveExtras()), person: r.createMesh(buildCrewMember(PLAYER_COLOR)) };
    }
    return this.meshes;
  }

  render(dt: number): void {
    const g = this.game;
    g.extraScale = this.tvOn ? tvTier(this.tvTierNow).scale : 1;
    if (this.state === 'menu' || this.tvOn) this.ui.setTags([]);
    if (this.state === 'town') this.renderTown();
    else if (this.state === 'live' || this.state === 'menu') this.renderLive(dt);
    else if (this.tvOn) this.renderBroadcast(dt);
    else {
      this.tvKey2 = '';
      this.renderHome();
    }
  }

  private townMeshes(): { town: GpuMesh; houses: Map<string, GpuMesh> } {
    if (!this.townMesh) this.townMesh = { town: this.game.renderer.createMesh(buildTown()), houses: new Map() };
    return this.townMesh;
  }

  private renderTown(): void {
    const g = this.game;
    const r = g.renderer;
    const m = this.townMeshes();
    const { x, y, yaw } = this.walker;
    const bob = this.walker.moving ? Math.abs(Math.sin(this.walker.stride * 2.4)) * 0.05 : 0;
    // The camera follows behind you but never inside a wall: when something is in the way it swings round to the side or front.
    let swing = 0;
    for (const a of [0, 0.7, -0.7, 1.4, -1.4, Math.PI]) {
      swing = a;
      if (!townBlocked(x - Math.cos(yaw + a) * 4.4, y - Math.sin(yaw + a) * 4.4, 0.5)) break;
    }
    const eye: [number, number, number] = [x - Math.cos(yaw + swing) * 4.4, y - Math.sin(yaw + swing) * 4.4, 2.7];
    const target: [number, number, number] = swing === 0 ? [x + Math.cos(yaw) * 3, y + Math.sin(yaw) * 3, 1.4] : [x, y, 1.3];
    g.beginView(eye, target, 62, 0.2);
    g.drawSky(eye);
    const id = mat4Identity();
    r.draw(m.town, id, { doubleSided: true });
    const tags: Array<{ x: number; y: number; text: string; near: number }> = [];
    const lv = g.lastView;
    const cv = r.canvas;
    const tag = (px: number, py: number, pz: number, text: string, far = 60) => {
      if (!lv || !cv) return;
      const pt = projectPoint(lv.view, lv.proj, [px, py, pz], cv.clientWidth, cv.clientHeight);
      if (pt && pt.depth < far) tags.push({ x: pt.x, y: pt.y, text, near: pt.depth });
    };
    this.wallet.data.props.forEach((prop, i) => {
      const key = `${i}:${prop.typeId}`;
      let hm = m.houses.get(key);
      if (!hm) {
        hm = r.createMesh(buildHouse(i, prop.typeId));
        m.houses.set(key, hm);
      }
      r.draw(hm, id, { doubleSided: true });
      const l = LOTS[i];
      if (l) tag(l.door.x, l.door.y, 5.2, this.world.homeAddrs[prop.pid] ?? prop.name, 45);
    });
    for (const q of BUILDINGS) tag(q.door.x, q.door.y, q.kind === 'stadium' ? 18 : 6.2, q.label, q.kind === 'stadium' || q.kind === 'arena' ? 110 : 55);
    for (const n of this.npcs.people) {
      r.draw(this.avatarMesh(avatarColor(n.id), 'stand', n.id), mat4Multiply(mat4Translation(n.x, n.y, 0), mat4RotationZ(n.yaw)), { spec: 0.1 });
      tag(n.x, n.y, 2.0, n.name, 18);
    }
    r.draw(this.avatarMesh(avatarColor(this.world.you.id), 'stand', this.world.you.id), mat4Multiply(mat4Translation(x, y, bob), mat4RotationZ(yaw)), { spec: 0.1 });
    this.drawCrowd(tags);
  }

  private renderLive(dt: number): void {
    const g = this.game;
    const r = g.renderer;
    const view = this.attended();
    if (view) {
      this.sync(view);
      if (view.mirror) view.director.update(view.mirror, dt);
    }
    const f = liveFrame(g.track);
    const m = this.ensureMeshes();
    const yaw = this.walker.yaw + f.heading;
    const here = liveToWorld(f, this.walker.x, this.walker.y);
    const ez = f.baseZ + this.walker.z;
    let eye: [number, number, number];
    let target: [number, number, number];
    if (this.state === 'menu') {
      const a = Date.now() / 6000;
      const c = liveToWorld(f, Math.sin(a) * 18, 14);
      eye = [c.x, c.y, f.baseZ + 6];
      const t = view?.mirror?.standings()[0];
      target = t ? [t.curr.x, t.curr.y, t.curr.z + 1] : [f.ox, f.oy, f.baseZ];
    } else {
      // Third person: behind and above the character; the track side (-y local) is where the action is.
      const back = 3.2;
      const sitting = this.pose !== 'stand';
      eye = [here.x - Math.cos(yaw) * back, here.y - Math.sin(yaw) * back, ez + (sitting ? 1.8 : 2.2)];
      target = [here.x + Math.cos(yaw) * 4, here.y + Math.sin(yaw) * 4, ez + 1.3];
    }
    g.beginView(eye, target, 62, 0.3);
    g.drawWorld(eye);
    const L = liveMatrix(f);
    r.draw(m.liveExtras, L, { doubleSided: true });
    if (this.state === 'live') {
      const bob = this.walker.moving ? Math.abs(Math.sin(this.walker.stride * 2.4)) * 0.05 : 0;
      const me = this.world.you.id;
      r.draw(this.avatarMesh(avatarColor(me), this.pose, me), mat4Multiply(mat4Translation(here.x, here.y, ez + (this.pose === 'stand' ? bob : 0)), mat4RotationZ(yaw)), { spec: 0.1 });
      this.drawCrowd();
    }
  }

  private roomMeshes(): { shell: GpuMesh; ceiling: GpuMesh; furniture: GpuMesh } {
    const r = this.game.renderer;
    const plan = this.plan;
    const planKey = (this.visit ? `v:${this.visit.address}` : this.wallet.here.pid) + JSON.stringify(plan);
    if (!this.homeMeshes || this.homeMeshes.key !== planKey) {
      const hm = buildHomeShell(plan);
      this.homeMeshes = { key: planKey, shell: r.createMesh(hm.shell), ceiling: r.createMesh(hm.ceiling) };
      this.furnitureMesh = null;
    }
    const tvIsOn = this.tvOn;
    const key = JSON.stringify(this.items) + tvIsOn;
    if (!this.furnitureMesh || this.furnitureMesh.key !== key) {
      this.furnitureMesh = { key, mesh: r.createMesh(buildFurniture(this.items, tvIsOn)) };
    }
    return { shell: this.homeMeshes.shell, ceiling: this.homeMeshes.ceiling, furniture: this.furnitureMesh.mesh };
  }

  private renderHome(): void {
    const g = this.game;
    const r = g.renderer;
    const plan = this.plan;
    const W = plan.plotW;
    const D = plan.plotD;
    const m = this.roomMeshes();
    let eye: [number, number, number];
    let target: [number, number, number];
    let fov = 72;
    const editing = this.ui.editorOpen;
    if (editing) {
      eye = [W / 2, D / 2 - 0.01, Math.max(W, D) * 0.9];
      target = [W / 2, D / 2, 0];
      fov = 55;
    } else {
      const bob = this.walker.moving ? Math.sin(this.walker.stride * 2.4) * 0.03 : 0;
      const ez = this.pose === 'sit' ? this.walker.z + 1.2 : this.pose === 'lie' ? this.walker.z + 0.36 : EYE + bob;
      eye = [this.walker.x, this.walker.y, ez];
      target = [this.walker.x + Math.cos(this.walker.yaw), this.walker.y + Math.sin(this.walker.yaw), ez - (this.pose === 'lie' ? -0.12 : 0.35)];
    }
    g.beginView(eye, target, fov, 0.1);
    const id = mat4Translation(0, 0, 0);
    r.draw(m.shell, id, { doubleSided: true });
    r.draw(m.furniture, id, { doubleSided: true, spec: 0.1 });
    if (!editing) {
      r.draw(m.ceiling, id, { doubleSided: true });
      this.drawCrowd();
    } else this.ui.setTags([]);
  }

  private avatarMesh(color: number, pose: Pose, id: number): GpuMesh {
    const key = `${color}:${pose}:${Math.abs(id) % 15}`;
    let m = this.avatarMeshes.get(key);
    if (!m) {
      m = this.game.renderer.createMesh(buildAvatar(color, pose, id));
      this.avatarMeshes.set(key, m);
    }
    return m;
  }

  /** Draw the other people in this place and put name tags above them. */
  private drawCrowd(extra: Array<{ x: number; y: number; text: string; near: number }> = []): void {
    const g = this.game;
    const r = g.renderer;
    const tags = extra;
    if (this.world.crowdPlace === this.desiredPlace()) {
      const f = this.state === 'live' ? liveFrame(g.track) : null;
      const cv = g.renderer.canvas;
      for (const p of this.world.crowd) {
        let wx = p.x;
        let wy = p.y;
        let wz = p.z;
        let yaw = p.yaw;
        if (f) {
          const w = liveToWorld(f, p.x, p.y);
          wx = w.x;
          wy = w.y;
          wz = f.baseZ + p.z;
          yaw = p.yaw + f.heading;
        }
        r.draw(this.avatarMesh(avatarColor(p.id), p.pose, p.id), mat4Multiply(mat4Translation(wx, wy, wz), mat4RotationZ(yaw)), { spec: 0.1 });
        const lv = g.lastView;
        if (!lv || !cv) continue;
        const head = p.pose === 'stand' ? 2.0 : p.pose === 'sit' ? 1.65 : 0.75;
        const pt = projectPoint(lv.view, lv.proj, [wx, wy, wz + head], cv.clientWidth, cv.clientHeight);
        if (pt && pt.depth < 40) tags.push({ x: pt.x, y: pt.y, text: p.name + (p.pose === 'sit' ? ' (sitting)' : p.pose === 'lie' ? ' (lying down)' : ''), near: pt.depth });
      }
    }
    this.ui.setTags(tags);
  }

  private pickFocus(view: ChannelView): Racer {
    const st = view.mirror!.standings();
    if (this.focusIndex >= 0 && this.focusIndex < st.length) return st[this.focusIndex];
    return view.director.current ?? st[0];
  }

  private renderBroadcast(dt: number): void {
    const g = this.game;
    const tier = tvTier(this.tvTierNow);
    const isBc = this.tvChannelId === 'bc';
    const view = this.viewOf(this.tvChannelId || this.channelId);
    if (!view) {
      g.beginView([0, 0, 5], [0, 10, 5], 50, 0.3);
      return;
    }
    this.sync(view);
    const race = view.mirror!;
    const track = race.track;
    view.director.update(race, dt);
    // The auto-director channel is told which camera and car are best; other channels use the viewer's camera choice.
    let camKind: string = tier.channels[Math.min(this.viewIndex, tier.channels.length - 1)].camera;
    let focus = this.pickFocus(view);
    if (isBc && this.world.bc) {
      camKind = this.world.bc.cam;
      focus = race.racers[this.world.bc.focus] ?? focus;
    } else if (camKind === 'pit') {
      const pitting = race.standings().find((q) => q.plan.pitPhase !== 'none' && !q.retired);
      if (pitting && this.focusIndex < 0) focus = pitting;
    }
    const len = track.length;
    // Which shots may the director use? The auto-director channel is told by the server; the viewer's own channels force one.
    const mode: DirectorMode = camKind === 'main' || camKind === 'timing' ? 'free' : (camKind as ShotKind);
    const key = `${view.meta.id}:${view.meta.rn}`;
    if (this.tvKey2 !== key) {
      this.tvKey2 = key;
      this.tvDirector.reset();
      this.rig.cut();
    }
    const pose = lerpSnapshot(focus.prev, focus.curr, g.alpha);
    const car = { x: pose.x, y: pose.y, z: focus.prev.z + (focus.curr.z - focus.prev.z) * g.alpha, heading: pose.heading, s: focus.s };
    const shot = this.tvDirector.update(dt, { mode, focus: focus.id, s: focus.s, len });
    if (this.tvDirector.cut) this.rig.cut();
    this.rig.step(shotView(shot, car, track, performance.now() / 1000), dt);
    const eye = this.rig.eye;
    const target = this.rig.target;
    const fov = this.rig.fov;
    const near = this.rig.near;
    const uiKind: TvViewModel['kind'] = shot.kind === 'onboard' || shot.kind === 'nose' ? 'onboard' : shot.kind === 'heli' ? 'heli' : shot.kind === 'pit' ? 'pit' : shot.kind === 'telemetry' ? 'telemetry' : camKind === 'timing' ? 'timing' : 'main';
    g.beginView(eye, target, fov, near);
    g.drawWorld(eye);
    const lines = view.linesFor(tier.tier);
    const line = lines[lines.length - 1] ?? null;
    if (line && line.id !== this.lastLine) {
      this.lastLine = line.id;
      if (this.voice) this.speak(line.text, line.who);
    }
    const chans = this.tvChannelList();
    const vm: TvViewModel = {
      channelLabel: `CH ${Math.max(0, chans.indexOf(this.tvChannelId)) + 1}/${chans.length}  ${isBc ? 'BROADCAST · auto director' : view.meta.title}`,
      viewName: mode === 'free' ? `${tier.channels.find((c) => c.camera === camKind)?.name ?? 'WORLD FEED'} · ${SHOT_NAMES[shot.kind]}` : SHOT_NAMES[shot.kind],
      kind: uiKind,
      graphics: tier.graphics,
      crt: tier.crt,
      tierName: tier.name,
      focus,
      race,
      circuit: track.def.name,
      line,
      voice: this.voice,
    };
    this.ui.renderTv(vm, dt);
  }

  private speak(text: string, who: string): void {
    try {
      const synth = window.speechSynthesis;
      if (!synth) return;
      const u = new SpeechSynthesisUtterance(text);
      u.pitch = who.startsWith('Maya') ? 1.3 : who.startsWith('Theo') ? 0.8 : 1;
      u.rate = 1.1;
      synth.cancel();
      synth.speak(u);
    } catch {
      /* speech is optional */
    }
  }

  /** Test hook: stand at a door in town (a building id, or `lot<N>` for a house lot). */
  devGoto(id: string): boolean {
    const q = BUILDINGS.find((b) => b.id === id);
    const lot = /^lot(\d+)$/.exec(id);
    const at = q ? q.door : lot ? LOTS[Number(lot[1])]?.door : null;
    if (!at) return false;
    if (this.state !== 'town') this.openTown();
    this.walker.x = at.x;
    this.walker.y = at.y;
    return true;
  }

  /** Debug/test hook. */
  debug() {
    const v = this.attended();
    return {
      state: this.state,
      money: this.wallet.money,
      tvOn: this.tvOn,
      channel: this.tvChannelId,
      attended: this.channelId,
      phase: v?.ph,
      raceNo: v?.meta.rn,
      world: this.world.status,
      channels: this.world.list().map((c) => c.meta.id),
      walker: { x: this.walker.x, y: this.walker.y, yaw: this.walker.yaw },
      propertyId: this.wallet.data.here,
      props: this.wallet.data.props.length,
      rooms: this.plan.rooms.length,
      items: this.items.length,
      tvTier: this.tvTierNow,
      visiting: this.visit?.address ?? null,
      pose: this.pose,
      crowd: this.world.crowd.map((p) => ({ id: p.id, name: p.name, pose: p.pose })),
      place: this.world.place,
      tvShare: this.world.tvShare,
      prompt: this.prompt,
      hunger: this.wallet.data.hunger,
      energy: this.wallet.data.energy,
      homeAddrs: this.world.homeAddrs,
      hasHome: this.wallet.hasHome,
      panel: this.ui.panelOpen ? this.ui.panelKind : null,
      npcs: this.npcs.people.length,
    };
  }
}

