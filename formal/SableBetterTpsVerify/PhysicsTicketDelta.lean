-- Java-Source: src/main/java/com/moepus/sablebettertps/mixin/ticket/PhysicsChunkTicketManagerMixin.java sha256:7632b9fc74f11bd9a49a3befc1c35861b0fd80e3ad680af4cc5f4d8dc07d0ff4
-- Java-Source: src/main/java/com/moepus/sablebettertps/ticket/PhysicsTicketEngine.java sha256:431735f75d2a5a8dcd77dd8d128755c6a547a1a2ae30991d2ecfdf691e4c1e78
namespace SableBetterTpsVerify.PhysicsTicketDelta

-- 64-bit signed Java `long` expiry comparison without wraparound (`now >= Long.MIN_VALUE + 20L && last < now - 20L`).
def int64Min : BitVec 64 := 0x8000000000000000#64

def isExpired64 (last now : BitVec 64) : Bool :=
  BitVec.sle (int64Min + 20#64) now && BitVec.slt last (now - 20#64)

theorem isExpired64_iff_exact_int (last now : BitVec 64) :
    isExpired64 last now = true ↔ last.toInt < now.toInt - 20 := by
  unfold isExpired64 int64Min
  have hl := last.isLt
  have hn := now.isLt
  simp only [Bool.and_eq_true, BitVec.sle_eq_decide, BitVec.slt_eq_decide, decide_eq_true_eq,
    BitVec.toInt_eq_toNat_cond, BitVec.toNat_sub, BitVec.toNat_add, BitVec.toNat_ofNat]
  omega

theorem isExpired64_min_boundary_safe :
    let t := int64Min + 10#64
    isExpired64 t t = false := by
  decide

structure SectionBox where
  x0 : Int
  x1 : Int
  y0 : Int
  y1 : Int
  z0 : Int
  z1 : Int
  deriving DecidableEq

structure CellPos where
  x : Int
  y : Int
  z : Int
  deriving DecidableEq

def SectionBox.contains (b : SectionBox) (p : CellPos) : Bool :=
  decide (b.x0 ≤ p.x ∧ p.x ≤ b.x1 ∧ b.y0 ≤ p.y ∧ p.y ≤ b.y1 ∧ b.z0 ≤ p.z ∧ p.z ≤ b.z1)

structure ShipFootprint where
  box : SectionBox
  columns : List (Int × Int)
  forced : Bool
  playerOnShip : Bool

structure CachedFootprint where
  box : SectionBox
  filled : CellPos → Bool
  needsFill : Bool

structure TicketWorld where
  cache : Nat → Option CachedFootprint
  residents : Nat → CellPos → Bool
  lastTick : CellPos → Option (BitVec 64)

def CacheSynced (w : TicketWorld) : Prop :=
  ∀ ship cell,
    (match w.cache ship with
     | none => false
     | some c => c.filled cell) = w.residents ship cell

def emptyWorld : TicketWorld :=
  { cache := fun _ => none
    residents := fun _ _ => false
    lastTick := fun _ => none }

theorem emptyWorld_synced : CacheSynced emptyWorld := by
  intro _ _; rfl

def transferShip (w : TicketWorld) (ship : Nat) (nextBox : SectionBox) : TicketWorld :=
  match w.cache ship with
  | none =>
    { w with cache := fun s => if s = ship then some ⟨nextBox, fun _ => false, true⟩ else w.cache s }
  | some old =>
    let nextFilled := fun cell => nextBox.contains cell && old.filled cell
    let nextRes := fun s cell => if s = ship then nextFilled cell else w.residents s cell
    { w with
      cache := fun s => if s = ship then some ⟨nextBox, nextFilled, true⟩ else w.cache s
      residents := nextRes }

theorem transferShip_preserves_sync (w : TicketWorld) (ship : Nat) (nextBox : SectionBox)
    (hsync : CacheSynced w) :
    CacheSynced (transferShip w ship nextBox) := by
  intro s cell
  by_cases hs : s = ship
  · subst hs
    cases hc : w.cache s with
    | none =>
      have h0 : w.residents s cell = false := by simpa [hc] using (hsync s cell).symm
      simp [transferShip, hc, h0]
    | some old => simp [transferShip, hc]
  · cases hc : w.cache ship <;> simpa [transferShip, hc, hs] using hsync s cell

def removeShip (w : TicketWorld) (ship : Nat) : TicketWorld :=
  { w with
    cache := fun s => if s = ship then none else w.cache s
    residents := fun s cell => if s = ship then false else w.residents s cell }

theorem removeShip_preserves_sync (w : TicketWorld) (ship : Nat) (hsync : CacheSynced w) :
    CacheSynced (removeShip w ship) := by
  intro s cell
  by_cases hs : s = ship
  · subst hs; simp [removeShip]
  · simpa [removeShip, hs] using hsync s cell

def fillSections (w : TicketWorld) (ship : Nat) (fp : ShipFootprint)
    (assumeAllLoaded : Bool) (colLoaded : Int × Int → Bool) (now : BitVec 64) : TicketWorld :=
  let cur := (w.cache ship).getD ⟨fp.box, fun _ => false, true⟩
  let colReady := fun cell => assumeAllLoaded || fp.forced || colLoaded (cell.x, cell.z)
  let nextFilled := fun cell =>
    cur.box.contains cell && (cur.filled cell || colReady cell)
  let allColsFilled := assumeAllLoaded || fp.forced || fp.columns.all colLoaded
  { cache := fun s =>
      if s = ship then some ⟨cur.box, nextFilled, !allColsFilled⟩ else w.cache s
    residents := fun s cell =>
      if s = ship then nextFilled cell else w.residents s cell
    lastTick := fun cell =>
      if nextFilled cell then some now else w.lastTick cell }

def chainProtected (chain : List Nat) (isForced hasPlayer : Nat → Bool) (protectPlayersCfg : Bool) : Bool :=
  chain.any (fun member => isForced member || (protectPlayersCfg && hasPlayer member))

def prepareFootprint (w : TicketWorld) (ship : Nat) (box : SectionBox) : TicketWorld :=
  match w.cache ship with
  | none => transferShip w ship box
  | some c => if c.box == box then w else transferShip w ship box

/-- Models the exact divergence between `updateShip` (`assumeAllLoaded = true`, synchronously inhabiting/force-loading
    all footprint columns when `forced` or `playerOnShip`) and `retainProtectedShip` (`assumeAllLoaded = false`,
    populating only already-loaded columns when unload is vetoed by a remote chain member). -/
def stepShip (w : TicketWorld) (ship : Nat) (fp : ShipFootprint)
    (colLoaded : Int × Int → Bool) (chain : List Nat)
    (isForced hasPlayer : Nat → Bool) (protectPlayersCfg : Bool)
    (now : BitVec 64) : TicketWorld :=
  let w1 := prepareFootprint w ship fp.box
  let allReady := fp.forced || (protectPlayersCfg && fp.playerOnShip) || fp.columns.all colLoaded
  if allReady then
    fillSections w1 ship fp true colLoaded now
  else if chainProtected chain isForced hasPlayer protectPlayersCfg then
    fillSections w1 ship { fp with forced := false } false colLoaded now
  else
    removeShip w1 ship

theorem prepareFootprint_preserves_sync_and_box (w : TicketWorld) (ship : Nat) (box : SectionBox)
    (hsync : CacheSynced w) :
    let w1 := prepareFootprint w ship box
    CacheSynced w1 ∧ ∃ c, w1.cache ship = some c ∧ c.box = box := by
  unfold prepareFootprint
  cases hc : w.cache ship with
  | none =>
    exact ⟨transferShip_preserves_sync w ship box hsync, ⟨box, fun _ => false, true⟩,
      by simp [transferShip, hc], rfl⟩
  | some c =>
    by_cases hb : c.box = box
    · exact ⟨by simpa [hb, hc] using hsync, c, by simp [hb, hc], hb⟩
    · have hbeq : (c.box == box) = false := beq_false_of_ne hb
      simp only [hbeq, Bool.false_eq_true, ↓reduceIte]
      exact ⟨transferShip_preserves_sync w ship box hsync,
        ⟨box, fun cell => box.contains cell && c.filled cell, true⟩,
        by simp [transferShip, hc], rfl⟩

theorem stepShip_preserves_sync (w : TicketWorld) (ship : Nat) (fp : ShipFootprint)
    (colLoaded : Int × Int → Bool) (chain : List Nat)
    (isForced hasPlayer : Nat → Bool) (protectPlayersCfg : Bool) (now : BitVec 64)
    (hsync : CacheSynced w) :
    CacheSynced (stepShip w ship fp colLoaded chain isForced hasPlayer protectPlayersCfg now) := by
  obtain ⟨hw1, _⟩ := prepareFootprint_preserves_sync_and_box w ship fp.box hsync
  have fillSync : ∀ fp' assumeAll,
      CacheSynced (fillSections (prepareFootprint w ship fp.box) ship fp' assumeAll colLoaded now) := by
    intro fp' assumeAll s cell
    by_cases hs : s = ship
    · subst hs; simp [fillSections]
    · simpa [fillSections, hs] using hw1 s cell
  unfold stepShip
  by_cases hr : (fp.forced || (protectPlayersCfg && fp.playerOnShip) || fp.columns.all colLoaded) = true
  · simp [hr, fillSync fp true]
  · simp only [Bool.not_eq_true] at hr
    by_cases hp : chainProtected chain isForced hasPlayer protectPlayersCfg = true
    · simp [hr, hp, fillSync { fp with forced := false } false]
    · simp only [Bool.not_eq_true] at hp
      simp [hr, hp, removeShip_preserves_sync _ ship hw1]

theorem vetoed_dependent_ship_registers_loaded_columns
    (w : TicketWorld) (shipA shipB : Nat) (colL colU : Int × Int) (cellL cellU : CellPos)
    (fp : ShipFootprint) (colLoaded : Int × Int → Bool) (chain : List Nat)
    (isForced hasPlayer : Nat → Bool) (now : BitVec 64)
    (hsync : CacheSynced w)
    (hFreshA : w.cache shipA = none)
    (hNotForced : fp.forced = false)
    (hNoLocalPlayer : fp.playerOnShip = false)
    (hcols : fp.columns = [colL, colU])
    (hL : colLoaded colL = true)
    (hU : colLoaded colU = false)
    (hcellBoundsL : fp.box.contains cellL = true)
    (hcellBoundsU : fp.box.contains cellU = true)
    (hcellColL : (cellL.x, cellL.z) = colL)
    (hcellColU : (cellU.x, cellU.z) = colU)
    (hbChain : shipB ∈ chain)
    (hbPlayer : hasPlayer shipB = true) :
    let w' := stepShip w shipA fp colLoaded chain isForced hasPlayer true now
    let wForced := stepShip w shipA { fp with forced := true } colLoaded chain isForced hasPlayer true now
    CacheSynced w' ∧
      w'.residents shipA cellL = true ∧
      w'.residents shipA cellU = false ∧
      wForced.residents shipA cellU = true ∧
      w'.lastTick cellL = some now ∧
      (∃ c, w'.cache shipA = some c ∧ c.needsFill = true) ∧
      (∃ cf, wForced.cache shipA = some cf ∧ cf.needsFill = false) := by
  intro w' wForced
  have hsync' := stepShip_preserves_sync w shipA fp colLoaded chain isForced hasPlayer true now hsync
  have hprot : chainProtected chain isForced hasPlayer true = true := by
    unfold chainProtected
    rw [List.any_eq_true]
    exact ⟨shipB, hbChain, by simp [hbPlayer]⟩
  have hallFalse : fp.columns.all colLoaded = false := by simp [hcols, hL, hU]
  have hReadyFalse : (fp.forced || (true && fp.playerOnShip) || fp.columns.all colLoaded) = false := by
    simp [hNotForced, hNoLocalPlayer, hallFalse]
  have hfillEq : w' = fillSections (prepareFootprint w shipA fp.box) shipA { fp with forced := false } false colLoaded now := by
    change stepShip w shipA fp colLoaded chain isForced hasPlayer true now = _
    unfold stepShip
    dsimp only
    rw [hReadyFalse, hprot]
    simp
  have hForcedEq : wForced = fillSections (prepareFootprint w shipA fp.box) shipA { fp with forced := true } true colLoaded now := by
    simp [wForced, stepShip]
  have hw1Cache : (prepareFootprint w shipA fp.box).cache shipA = some ⟨fp.box, fun _ => false, true⟩ := by
    simp [prepareFootprint, transferShip, hFreshA]
  have hcolCellL : colLoaded (cellL.x, cellL.z) = true := hcellColL ▸ hL
  have hcolCellU : colLoaded (cellU.x, cellU.z) = false := hcellColU ▸ hU
  refine ⟨hsync', ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp [hfillEq, fillSections, hw1Cache, hcellBoundsL, hcolCellL]
  · simp [hfillEq, fillSections, hw1Cache, hcellBoundsU, hcolCellU]
  · simp [hForcedEq, fillSections, hw1Cache, hcellBoundsU]
  · simp [hfillEq, fillSections, hw1Cache, hcellBoundsL, hcolCellL]
  · simp [hfillEq, fillSections, hallFalse]
  · simp [hForcedEq, fillSections]

def expireCell (w : TicketWorld) (cell : CellPos) (colLoaded hasPlot : Bool) (now : BitVec 64) : TicketWorld :=
  match w.lastTick cell with
  | none => w
  | some last =>
    if colLoaded && (hasPlot || !isExpired64 last now) then w
    else
      { cache := fun s => (w.cache s).map fun c =>
          if c.filled cell then
            { c with filled := fun x => if x = cell then false else c.filled x, needsFill := true }
          else c
        residents := fun s x => if x = cell then false else w.residents s x
        lastTick := fun x => if x = cell then none else w.lastTick x }

theorem expireCell_preserves_sync (w : TicketWorld) (cell : CellPos) (colLoaded hasPlot : Bool)
    (now : BitVec 64) (hsync : CacheSynced w) :
    CacheSynced (expireCell w cell colLoaded hasPlot now) := by
  intro s x
  unfold expireCell
  cases ht : w.lastTick cell with
  | none => exact hsync s x
  | some last =>
    by_cases hkeep : (colLoaded && (hasPlot || !isExpired64 last now)) = true
    · simp only [hkeep, ↓reduceIte]
      exact hsync s x
    · simp only [Bool.not_eq_true] at hkeep
      simp only [hkeep, Bool.false_eq_true, ↓reduceIte]
      cases hc : w.cache s with
      | none =>
        by_cases hx : x = cell
        · subst hx; simp
        · simpa [hc, hx] using hsync s x
      | some c =>
        by_cases hfill : c.filled cell = true
        · by_cases hx : x = cell
          · subst hx; simp [hfill]
          · simpa [hc, hfill, hx] using hsync s x
        · simp only [Bool.not_eq_true] at hfill
          by_cases hx : x = cell
          · subst hx
            have hresFalse : w.residents s x = false := by simpa [hc, hfill] using (hsync s x).symm
            rw [hresFalse]
            simp [hfill]
          · simpa [hc, hfill, hx] using hsync s x

inductive TicketEvent where
  | step (ship : Nat) (fp : ShipFootprint) (colLoaded : Int × Int → Bool)
      (chain : List Nat) (isForced hasPlayer : Nat → Bool) (protectPlayersCfg : Bool) (now : BitVec 64)
  | remove (ship : Nat)
  | expire (cell : CellPos) (colLoaded hasPlot : Bool) (now : BitVec 64)

def applyEvent (w : TicketWorld) : TicketEvent → TicketWorld
  | .step ship fp colLoaded chain isForced hasPlayer protectPlayersCfg now =>
    stepShip w ship fp colLoaded chain isForced hasPlayer protectPlayersCfg now
  | .remove ship => removeShip w ship
  | .expire cell colLoaded hasPlot now => expireCell w cell colLoaded hasPlot now

def runEvents : TicketWorld → List TicketEvent → TicketWorld
  | w, [] => w
  | w, e :: es => runEvents (applyEvent w e) es

theorem runEvents_preserves_sync (w : TicketWorld) (events : List TicketEvent) (hsync : CacheSynced w) :
    CacheSynced (runEvents w events) := by
  induction events generalizing w with
  | nil => exact hsync
  | cons e es ih =>
    apply ih
    cases e with
    | step ship fp colLoaded chain isForced hasPlayer protectPlayersCfg now =>
      exact stepShip_preserves_sync w ship fp colLoaded chain isForced hasPlayer protectPlayersCfg now hsync
    | remove ship =>
      exact removeShip_preserves_sync w ship hsync
    | expire cell colLoaded hasPlot now =>
      exact expireCell_preserves_sync w cell colLoaded hasPlot now hsync

theorem runEvents_from_empty_synced (events : List TicketEvent) :
    CacheSynced (runEvents emptyWorld events) :=
  runEvents_preserves_sync emptyWorld events emptyWorld_synced

abbrev ColumnCache := Int × Int → Option Bool

def emptyColumnCache : ColumnCache := fun _ => none

def queryColumnCached (cache : ColumnCache) (oracle : Int × Int → Bool) (col : Int × Int) :
    Bool × ColumnCache :=
  match cache col with
  | some v => (v, cache)
  | none =>
    let v := oracle col
    (v, fun c => if c = col then some v else cache c)

def invalidateColumn (cache : ColumnCache) (col : Int × Int) : ColumnCache :=
  fun c => if c = col then none else cache c

def ColumnCacheSound (cache : ColumnCache) (oracle : Int × Int → Bool) : Prop :=
  ∀ c v, cache c = some v → v = oracle c

theorem queryColumnCached_sound (cache : ColumnCache) (oracle : Int × Int → Bool) (col : Int × Int)
    (hsound : ColumnCacheSound cache oracle) :
    let (res, cache') := queryColumnCached cache oracle col
    res = oracle col ∧ ColumnCacheSound cache' oracle := by
  unfold queryColumnCached
  cases hc : cache col with
  | some v =>
    exact ⟨hsound col v hc, hsound⟩
  | none =>
    refine ⟨rfl, fun c v hv => ?_⟩
    by_cases hcc : c = col
    · subst hcc; simp at hv; exact hv.symm
    · simp [hcc] at hv; exact hsound c v hv

theorem invalidateColumn_restores_soundness_after_single_flip
    (cache : ColumnCache) (oldOracle newOracle : Int × Int → Bool) (flipped : Int × Int)
    (hsound : ColumnCacheSound cache oldOracle)
    (hunchanged : ∀ c, c ≠ flipped → newOracle c = oldOracle c) :
    ColumnCacheSound (invalidateColumn cache flipped) newOracle := by
  intro c v hv
  unfold invalidateColumn at hv
  by_cases hcf : c = flipped
  · subst hcf; simp at hv
  · simp only [hcf, ↓reduceIte] at hv
    rw [hunchanged c hcf]
    exact hsound c v hv

/-- Ship-level stationary residency renewal with vacate write-back (`PhysicsTicketEngine.Footprint.lastRefreshedTick`
    + `uninhabitedTickets`): stationary ships update a single per-ship timestamp (`0` per-section writes), while shared
    sections write back the departing ship's timestamp upon departure and expire at the exact `20`-tick window after
    the last resident leaves. -/
def maxTick64 (a? b? : Option (BitVec 64)) : Option (BitVec 64) :=
  match a?, b? with
  | none, y => y
  | x, none => x
  | some a, some b => some (if BitVec.slt a b then b else a)

structure LazyResidencyState where
  residents : Nat → CellPos → Bool
  shipTick : Nat → Option (BitVec 64)
  vacatedTick : CellPos → Option (BitVec 64)

def stationRefreshShip (s : LazyResidencyState) (ship : Nat) (now : BitVec 64) : LazyResidencyState :=
  { s with shipTick := fun sh => if sh = ship then some now else s.shipTick sh }

def vacateCell (s : LazyResidencyState) (ship : Nat) (cell : CellPos) : LazyResidencyState :=
  { s with
    residents := fun sh x => if sh = ship ∧ x = cell then false else s.residents sh x
    vacatedTick := fun x =>
      if x = cell && s.residents ship cell then maxTick64 (s.vacatedTick cell) (s.shipTick ship)
      else s.vacatedTick x }

def shouldExpireLazy (s : LazyResidencyState) (activeShips : List Nat) (cell : CellPos)
    (colLoaded hasPlot : Bool) (now : BitVec 64) : Bool :=
  !colLoaded ||
    (activeShips.all (fun sh => !s.residents sh cell) &&
      !hasPlot &&
      match s.vacatedTick cell with
      | none => false
      | some last => isExpired64 last now)

theorem stationary_ship_refresh_zero_section_writes (s : LazyResidencyState) (ship : Nat) (now : BitVec 64) :
    (stationRefreshShip s ship now).vacatedTick = s.vacatedTick ∧
      (stationRefreshShip s ship now).residents = s.residents :=
  ⟨rfl, rfl⟩

theorem occupied_section_never_time_expires
    (s : LazyResidencyState) (activeShips : List Nat) (ship : Nat) (cell : CellPos)
    (hasPlot : Bool) (now : BitVec 64)
    (hMem : ship ∈ activeShips)
    (hRes : s.residents ship cell = true) :
    shouldExpireLazy s activeShips cell true hasPlot now = false := by
  unfold shouldExpireLazy
  have hAllFalse : activeShips.all (fun sh => !s.residents sh cell) = false := by
    rw [List.all_eq_false]
    exact ⟨ship, hMem, by simp [hRes]⟩
  simp [hAllFalse]

theorem shared_section_expires_iff_window_after_last_departure
    (shipA shipB : Nat) (cell : CellPos) (tA tB now : BitVec 64)
    (hne : shipA ≠ shipB)
    (hOrder : BitVec.sle tA tB = true) :
    let s0 : LazyResidencyState :=
      { residents := fun sh x => decide ((sh = shipA ∨ sh = shipB) ∧ x = cell)
        shipTick := fun sh => if sh = shipA then some tA else if sh = shipB then some tB else none
        vacatedTick := fun _ => none }
    let sAfterA := vacateCell s0 shipA cell
    let sAfterBoth := vacateCell sAfterA shipB cell
    -- While `shipB` still resides in `cell` after `shipA` leaves, `cell` never time-expires:
    shouldExpireLazy sAfterA [shipA, shipB] cell true false now = false ∧
      -- Once `shipB` also leaves, `cell` expires at `now` iff `isExpired64 tB now` (`tB.toInt < now.toInt - 20`):
      shouldExpireLazy sAfterBoth [shipA, shipB] cell true false now = isExpired64 tB now := by
  intro s0 sAfterA sAfterBoth
  have hba : shipB ≠ shipA := Ne.symm hne
  have hResBInAfterA : sAfterA.residents shipB cell = true := by
    simp [sAfterA, vacateCell, s0, hba]
  have hStillProtected : shouldExpireLazy sAfterA [shipA, shipB] cell true false now = false :=
    occupied_section_never_time_expires sAfterA [shipA, shipB] shipB cell false now (by simp) hResBInAfterA
  refine ⟨hStillProtected, ?_⟩
  have hMaxEq : (if BitVec.slt tA tB then tB else tA) = tB := by
    by_cases hlt : BitVec.slt tA tB = true
    · simp [hlt]
    · simp only [Bool.not_eq_true] at hlt
      simp only [hlt, Bool.false_eq_true, ↓reduceIte]
      have ha := tA.isLt
      have hb := tB.isLt
      simp only [BitVec.sle_eq_decide, decide_eq_true_eq, BitVec.toInt_eq_toNat_cond] at hOrder
      simp only [BitVec.slt_eq_decide, decide_eq_false_iff_not, BitVec.toInt_eq_toNat_cond] at hlt
      apply BitVec.eq_of_toNat_eq
      omega
  have hVacBoth : sAfterBoth.vacatedTick cell = some tB := by
    simp [sAfterBoth, sAfterA, vacateCell, s0, hne, hba, maxTick64, hMaxEq]
  have hNoResA : sAfterBoth.residents shipA cell = false := by
    simp [sAfterBoth, sAfterA, vacateCell, s0, hne]
  have hNoResB : sAfterBoth.residents shipB cell = false := by
    simp [sAfterBoth, vacateCell]
  unfold shouldExpireLazy
  simp [hNoResA, hNoResB, hVacBoth]

/-- Player-protected inhabited column ticket lifecycle (`PhysicsTicketEngine.updateShip` + `updateInhabitedColumn`
    interacting with `expireForcedInhabitedChunks` and `DistanceManager.inBlockTickingRange`):
    retaining `f.inhabited[col]` renewal while `protectPlayers && playerInBox` holds prevents self-induced
    22-tick ticket expiry, chunk demotion, and section re-packing, while still releasing the ticket at the
    exact 20-tick window once the player leaves the ship's bounding box and never allocating forced tickets
    for columns that were already naturally loaded. -/
def expireInhabitedTicket (t? : Option (BitVec 64)) (now : BitVec 64) : Option (BitVec 64) :=
  match t? with
  | none => none
  | some last => if isExpired64 last now then none else some last

def shouldInhabitStock (forced loaded protectPlayers playerInBox : Bool) : Bool :=
  if forced then true
  else if !loaded then protectPlayers && playerInBox
  else false

def shouldInhabitColumn (forced loaded heldActive protectPlayers playerInBox : Bool) : Bool :=
  if forced then true
  else if !loaded then protectPlayers && playerInBox
  else if heldActive && protectPlayers then playerInBox
  else false

structure InhabitedColumnState where
  held : Option (BitVec 64)
  forcedTicket : Option (BitVec 64)
  prevForced : Bool
  sectionResident : Bool
  deriving DecidableEq

structure ColumnTickOutcome where
  state : InhabitedColumnState
  evictedSection : Bool
  repackedSection : Bool
  calledInhabitChunk : Bool
  deriving DecidableEq

def stepInhabitedColumnWith
    (policy : Bool → Bool → Bool → Bool → Bool → Bool)
    (s : InhabitedColumnState)
    (naturalLoaded forced protectPlayers playerInBox : Bool)
    (now : BitVec 64) : ColumnTickOutcome :=
  let loaded := naturalLoaded || s.forcedTicket.isSome
  let evicted := s.sectionResident && !loaded
  let resAfterExpire := s.sectionResident && loaded
  let ftAfterExpire := expireInhabitedTicket s.forcedTicket now
  let inhabit := policy forced loaded s.held.isSome protectPlayers playerInBox
  let needRegister :=
    inhabit &&
      match s.held with
      | none => true
      | some last => isExpired64 last now || (forced && !s.prevForced)
  let nextHeld := if inhabit then some now else expireInhabitedTicket s.held now
  let nextForcedTicket := if inhabit then some now else ftAfterExpire
  let nextResident := if forced || loaded || inhabit then true else resAfterExpire
  { state := ⟨nextHeld, nextForcedTicket, forced, nextResident⟩
    evictedSection := evicted
    repackedSection := !resAfterExpire && nextResident
    calledInhabitChunk := needRegister }

def runStockColumnTicks : InhabitedColumnState → Nat → BitVec 64 → List ColumnTickOutcome
  | _, 0, _ => []
  | s, n + 1, now =>
    let out := stepInhabitedColumnWith
      (fun forced loaded _ protectPlayers playerInBox => shouldInhabitStock forced loaded protectPlayers playerInBox)
      s false false true true now
    out :: runStockColumnTicks out.state n (now + 1#64)

-- Concrete regression witness: under the unretained `!loaded`-only rule, an overhanging player-protected column
-- inhabited at tick 0 stops renewing on ticks 1..20, expires its `DistanceManager` ticket at tick 21, and evicts
-- + re-packs its Rapier sections at tick 22.
theorem stock_unretained_rule_evicts_and_repacks_at_tick_22 :
    let init : InhabitedColumnState := ⟨none, none, false, false⟩
    let trace := runStockColumnTicks init 23 0#64
    (trace[22]?).map ColumnTickOutcome.evictedSection = some true ∧
      (trace[22]?).map ColumnTickOutcome.repackedSection = some true ∧
      (trace[22]?).map ColumnTickOutcome.calledInhabitChunk = some true := by
  decide

theorem naturally_loaded_column_never_allocates_forced_ticket
    (prevForced sectionResident protectPlayers playerInBox : Bool) (now : BitVec 64) :
    let s0 : InhabitedColumnState := ⟨none, none, prevForced, sectionResident⟩
    let out := stepInhabitedColumnWith shouldInhabitColumn s0 true false protectPlayers playerInBox now
    out.state.held = none ∧
      out.state.forcedTicket = none ∧
      out.calledInhabitChunk = false ∧
      out.evictedSection = false := by
  simp [stepInhabitedColumnWith, shouldInhabitColumn, expireInhabitedTicket]

private theorem toInt_add_one_of_noWrap (t : BitVec 64)
    (hNoWrap : t.toInt + 1 ≤ 9223372036854775807) :
    (t + 1#64).toInt = t.toInt + 1 := by
  have ht := t.isLt
  simp only [BitVec.toInt_eq_toNat_cond, BitVec.toNat_add, BitVec.toNat_ofNat] at hNoWrap ⊢
  omega

private theorem not_expired_step_one (t : BitVec 64)
    (hNoWrap : t.toInt + 1 ≤ 9223372036854775807) :
    isExpired64 t (t + 1#64) = false := by
  cases hexp : isExpired64 t (t + 1#64) with
  | false => rfl
  | true =>
    rw [isExpired64_iff_exact_int] at hexp
    have h1 := toInt_add_one_of_noWrap t hNoWrap
    omega

theorem steady_player_protection_step_zero_churn
    (t : BitVec 64) (naturalLoaded prevForced : Bool)
    (hNoWrap : t.toInt + 1 ≤ 9223372036854775807) :
    let s : InhabitedColumnState := ⟨some t, some t, prevForced, true⟩
    let out := stepInhabitedColumnWith shouldInhabitColumn s naturalLoaded false true true (t + 1#64)
    out.state = ⟨some (t + 1#64), some (t + 1#64), false, true⟩ ∧
      out.evictedSection = false ∧
      out.repackedSection = false ∧
      out.calledInhabitChunk = false := by
  have hne : isExpired64 t (t + 1#64) = false := not_expired_step_one t hNoWrap
  simp [stepInhabitedColumnWith, shouldInhabitColumn, hne]

def runSteadyPlayerProtected : InhabitedColumnState → Nat → Bool → BitVec 64 → List ColumnTickOutcome
  | _, 0, _, _ => []
  | s, n + 1, naturalLoaded, now =>
    let out := stepInhabitedColumnWith shouldInhabitColumn s naturalLoaded false true true now
    out :: runSteadyPlayerProtected out.state n naturalLoaded (now + 1#64)

-- Inductive multi-tick horizon proof: once inhabited at `t0`, for ANY number of subsequent ticks `n`
-- while the player remains in the ship's bounding box, there are ZERO section evictions, ZERO section re-packs,
-- and ZERO `inhabitChunk` re-registrations!
theorem steady_player_protection_horizon_zero_churn
    (n : Nat) (t0 : BitVec 64) (naturalLoaded prevForced : Bool)
    (hBound : t0.toInt + (n : Int) ≤ 9223372036854775807) :
    let s0 : InhabitedColumnState := ⟨some t0, some t0, prevForced, true⟩
    ∀ out ∈ runSteadyPlayerProtected s0 n naturalLoaded (t0 + 1#64),
      out.evictedSection = false ∧
        out.repackedSection = false ∧
        out.calledInhabitChunk = false := by
  induction n generalizing t0 prevForced with
  | zero =>
    intro _ out hMem
    cases hMem
  | succ k ih =>
    intro s0 out hMem
    have hStepBound : t0.toInt + 1 ≤ 9223372036854775807 := by omega
    have hStep := steady_player_protection_step_zero_churn t0 naturalLoaded prevForced hStepBound
    simp only [runSteadyPlayerProtected, List.mem_cons] at hMem
    rcases hMem with rfl | hTail
    · exact hStep.2
    · rw [hStep.1] at hTail
      have ht1 := toInt_add_one_of_noWrap t0 hStepBound
      have hNextBound : (t0 + 1#64).toInt + (k : Int) ≤ 9223372036854775807 := by omega
      exact ih (t0 + 1#64) false hNextBound out hTail

-- Grace-period absence & re-entry proof: while `!isExpired64 tLast tOff`, stepping off the ship pauses timestamp
-- renewal without dropping ownership (`held = some tLast`); returning at any `tRet` before expiry (`!isExpired64 tLast tRet`)
-- renews the existing ticket in-place (`calledInhabitChunk = false`) to `some tRet`, and all subsequent ticks `n`
-- proceed with zero section evictions and zero section re-packs!
theorem grace_period_reentry_renews_same_ticket_zero_churn
    (tLast tOff tRet : BitVec 64) (n : Nat) (naturalLoaded : Bool)
    (hOffUnexpired : isExpired64 tLast tOff = false)
    (hRetUnexpired : isExpired64 tLast tRet = false)
    (hHorizonBound : tRet.toInt + (n : Int) ≤ 9223372036854775807) :
    let s0 : InhabitedColumnState := ⟨some tLast, some tLast, false, true⟩
    let outOff := stepInhabitedColumnWith shouldInhabitColumn s0 naturalLoaded false true false tOff
    let outRet := stepInhabitedColumnWith shouldInhabitColumn outOff.state naturalLoaded false true true tRet
    outOff.state = ⟨some tLast, some tLast, false, true⟩ ∧
      outOff.evictedSection = false ∧
      outOff.repackedSection = false ∧
      outRet.state = ⟨some tRet, some tRet, false, true⟩ ∧
      outRet.calledInhabitChunk = false ∧
      outRet.evictedSection = false ∧
      outRet.repackedSection = false ∧
      (∀ out ∈ runSteadyPlayerProtected outRet.state n naturalLoaded (tRet + 1#64),
        out.evictedSection = false ∧
          out.repackedSection = false ∧
          out.calledInhabitChunk = false) := by
  intro s0 outOff outRet
  have hOff : outOff = ⟨⟨some tLast, some tLast, false, true⟩, false, false, false⟩ := by
    simp [outOff, s0, stepInhabitedColumnWith, shouldInhabitColumn, expireInhabitedTicket, hOffUnexpired]
  have hRet : outRet = ⟨⟨some tRet, some tRet, false, true⟩, false, false, false⟩ := by
    dsimp only [outRet]
    rw [hOff]
    simp [stepInhabitedColumnWith, shouldInhabitColumn, hRetUnexpired]
  refine ⟨by rw [hOff], by rw [hOff], by rw [hOff], by rw [hRet], by rw [hRet], by rw [hRet], by rw [hRet], ?_⟩
  dsimp only [outRet]
  rw [hOff]
  have hState : (stepInhabitedColumnWith shouldInhabitColumn ⟨some tLast, some tLast, false, true⟩ naturalLoaded false true true tRet).state =
      ⟨some tRet, some tRet, false, true⟩ := by
    simp [stepInhabitedColumnWith, shouldInhabitColumn, hRetUnexpired]
  rw [hState]
  exact steady_player_protection_horizon_zero_churn n tRet naturalLoaded false hHorizonBound

def runPlayerSchedule : InhabitedColumnState → List Bool → Bool → BitVec 64 → List ColumnTickOutcome
  | _, [], _, _ => []
  | s, present :: rest, naturalLoaded, now =>
    let out := stepInhabitedColumnWith shouldInhabitColumn s naturalLoaded false true present now
    out :: runPlayerSchedule out.state rest naturalLoaded (now + 1#64)

-- Concrete round-trip regression trace: last renewed at `t = 360`, absent for 1 tick at `t = 361`, back on board
-- from `t = 362` through `t = 385` (crossing `380`, `381`, `382`): at `t = 380` the ticket timestamp is `380`,
-- and across the entire 25-tick window zero evictions, zero re-packs, and zero `inhabitChunk` calls occur.
theorem brief_departure_361_reentry_362_survives_past_382 :
    let s360 : InhabitedColumnState := ⟨some 360#64, some 360#64, false, true⟩
    let schedule : List Bool := false :: List.replicate 24 true
    let trace := runPlayerSchedule s360 schedule false 361#64
    (trace[19]?).map (fun o => o.state.forcedTicket) = some (some 380#64) ∧
      trace.all (fun o => !o.evictedSection && !o.repackedSection && !o.calledInhabitChunk) = true := by
  decide

-- Permanent departure three-phase timeline:
-- (1) within the 20-tick grace window (`!isExpired64 tLeave tGrace`), both `held` and `forcedTicket` retain `some tLeave`;
-- (2) at exact expiry (`isExpired64 tLeave tExpire = true`), both `held` and `forcedTicket` clear to `none` while the
--     column is still loaded prior to `DistanceManager` update;
-- (3) on the following tick `tDemote` on an overhanging column (`naturalLoaded = false`), the column demotes and
--     evicts its section (`evictedSection = true`, `sectionResident = false`).
theorem permanent_departure_three_phase_timeline
    (tLeave tGrace tExpire tDemote : BitVec 64)
    (hGrace : isExpired64 tLeave tGrace = false)
    (hExpire : isExpired64 tLeave tExpire = true) :
    let sActive : InhabitedColumnState := ⟨some tLeave, some tLeave, false, true⟩
    let outGrace := stepInhabitedColumnWith shouldInhabitColumn sActive false false true false tGrace
    let outExpire := stepInhabitedColumnWith shouldInhabitColumn outGrace.state false false true false tExpire
    let outDemote := stepInhabitedColumnWith shouldInhabitColumn outExpire.state false false true false tDemote
    outGrace.state = ⟨some tLeave, some tLeave, false, true⟩ ∧
      outGrace.evictedSection = false ∧
      outExpire.state = ⟨none, none, false, true⟩ ∧
      outExpire.evictedSection = false ∧
      outDemote.state = ⟨none, none, false, false⟩ ∧
      outDemote.evictedSection = true := by
  simp [stepInhabitedColumnWith, shouldInhabitColumn, expireInhabitedTicket, hGrace, hExpire]

end SableBetterTpsVerify.PhysicsTicketDelta
