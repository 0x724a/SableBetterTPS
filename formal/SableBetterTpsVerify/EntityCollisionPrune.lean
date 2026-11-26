-- Java-Source: src/main/java/com/moepus/sablebettertps/collision/CollisionFrameStack.java sha256:17c2d76e8a0df8bbbfcbc91100c6f6f9cfb6e69945dc419b23fa13342bf261c2
-- Java-Source: src/main/java/com/moepus/sablebettertps/collision/CollisionScratchAccess.java sha256:ba6daf5210ce58f387ee7355527ef665df7f066c47735af1bcb87c4bac9d921b
-- Java-Source: src/main/java/com/moepus/sablebettertps/collision/PlotChunkLookup.java sha256:5511c776e2cb305acfe95122eba273cc1d4e3c1dc9199e4bfc3cebe57e9fb2fb
-- Java-Source: src/main/java/com/moepus/sablebettertps/collision/SparseBlockPositions.java sha256:2cabf68b443986e08c287d0d63c303c30e07bb063f81d437edcbbe0e604b4ce4
-- Java-Source: src/main/java/com/moepus/sablebettertps/collision/SubLevelVoxelScan.java sha256:437b13f54bd04875c52486e9fdbf1550e4917e9c1296031462d8f29c578e0b18
-- Java-Source: src/main/java/com/moepus/sablebettertps/mixin/collision/LevelPlotMixin.java sha256:3108c4de56cb08c6f3bb0722c64c5e741dd9a75c5ce92a4e20f3e18985729576
-- Java-Source: src/main/java/com/moepus/sablebettertps/mixin/collision/LevelReusedVectorsMixin.java sha256:a17dd8006d976ceba4c1e212589e4da411d596c3f2007ef4a4a2baa27d94f51b
-- Java-Source: src/main/java/com/moepus/sablebettertps/mixin/collision/SubLevelEntityCollisionMixin.java sha256:27672e834cb75637c8a4400fe23578c8e5008f060b84e453286cdeb3e31aecdf
-- Java-Source: src/main/java/com/moepus/sablebettertps/rapier/ScratchPool.java sha256:7e7b822e86ddd767e3b4423b113b247368f4f7100c4ef5a0bfce2ffdd14dcadf

namespace SableBetterTpsVerify.WorkspaceSlot

structure PoolState where
  free : List Nat
  inUse : List Nat
  nextFresh : Nat
  deriving DecidableEq

def wf (s : PoolState) : Prop :=
  s.free.Nodup ∧
    s.inUse.Nodup ∧
    (∀ x ∈ s.free, x ∉ s.inUse ∧ x < s.nextFresh) ∧
    (∀ x ∈ s.inUse, x < s.nextFresh)

def acquire (s : PoolState) : PoolState × Nat :=
  match s.free with
  | id :: rest =>
    ({ free := rest, inUse := id :: s.inUse, nextFresh := s.nextFresh }, id)
  | [] =>
    let id := s.nextFresh
    ({ free := [], inUse := id :: s.inUse, nextFresh := id + 1 }, id)

def release (cap : Nat) (s : PoolState) (id : Nat) : PoolState :=
  let remaining := s.inUse.erase id
  if id ∈ s.inUse then
    if s.free.length < cap then
      { s with free := id :: s.free, inUse := remaining }
    else
      { s with inUse := remaining }
  else
    s

theorem acquire_preserves_wf_and_disjoint (s : PoolState) (hwf : wf s) :
    let (s', id) := acquire s
    wf s' ∧ id ∈ s'.inUse ∧ id ∉ s.inUse := by
  rcases hwf with ⟨hfnodup, hunodup, hfree, hinuse⟩
  cases hf : s.free with
  | nil =>
    have hnot : s.nextFresh ∉ s.inUse := by
      intro hm
      have hlt := hinuse s.nextFresh hm
      omega
    simp only [acquire, hf]
    refine ⟨⟨by simp, List.nodup_cons.mpr ⟨hnot, hunodup⟩, ?_, ?_⟩, by simp, hnot⟩
    · intro x hx
      simp at hx
    · intro x hx
      dsimp only at hx ⊢
      rcases List.mem_cons.mp hx with rfl | hx'
      · omega
      · have := hinuse x hx'; omega
  | cons id rest =>
    rw [hf] at hfnodup
    have ⟨hidNotRest, hrestNodup⟩ := List.nodup_cons.mp hfnodup
    have ⟨hidNotUse, hidLt⟩ := hfree id (by simp [hf])
    simp only [acquire, hf]
    refine ⟨⟨hrestNodup, List.nodup_cons.mpr ⟨hidNotUse, hunodup⟩, ?_, ?_⟩, by simp, hidNotUse⟩
    · intro x hx
      have hxFree : x ∈ s.free := by simp [hf, hx]
      have ⟨hxNotUse, hxLt⟩ := hfree x hxFree
      have hxNe : x ≠ id := fun h => hidNotRest (h ▸ hx)
      exact ⟨by simp [hxNe, hxNotUse], hxLt⟩
    · intro x hx
      rcases List.mem_cons.mp hx with rfl | hx'
      · exact hidLt
      · exact hinuse x hx'

theorem not_mem_erase_of_nodup (id : Nat) :
    ∀ (xs : List Nat), xs.Nodup → id ∉ xs.erase id
  | [], _ => by simp
  | a :: as, hnd => by
    obtain ⟨haNotAs, hasNd⟩ := List.nodup_cons.mp hnd
    by_cases ha : a = id
    · subst ha
      simpa [List.erase_cons_head] using haNotAs
    · have ha' : (a == id) = false := beq_false_of_ne ha
      simp only [List.erase_cons, ha', Bool.false_eq_true, ↓reduceIte, List.mem_cons, not_or]
      exact ⟨Ne.symm ha, not_mem_erase_of_nodup id as hasNd⟩

theorem release_preserves_wf (cap : Nat) (s : PoolState) (id : Nat) (hwf : wf s) :
    wf (release cap s id) ∧ id ∉ (release cap s id).inUse := by
  have hwfOrig := hwf
  rcases hwf with ⟨hfnodup, hunodup, hfree, hinuse⟩
  by_cases hin : id ∈ s.inUse
  · have heraseNodup : (s.inUse.erase id).Nodup := hunodup.erase id
    have hidNotErase : id ∉ s.inUse.erase id := not_mem_erase_of_nodup id s.inUse hunodup
    have hidNotFree : id ∉ s.free := fun hf => (hfree id hf).1 hin
    have hidLt : id < s.nextFresh := hinuse id hin
    by_cases hcap : s.free.length < cap
    · simp only [release, hin, hcap, ↓reduceIte]
      refine ⟨⟨List.nodup_cons.mpr ⟨hidNotFree, hfnodup⟩, heraseNodup, ?_, ?_⟩, hidNotErase⟩
      · intro x hx
        rcases List.mem_cons.mp hx with rfl | hx'
        · exact ⟨hidNotErase, hidLt⟩
        · exact ⟨fun hm => (hfree x hx').1 (List.mem_of_mem_erase hm), (hfree x hx').2⟩
      · intro x hx
        exact hinuse x (List.mem_of_mem_erase hx)
    · simp only [release, hin, hcap, ↓reduceIte]
      refine ⟨⟨hfnodup, heraseNodup, ?_, ?_⟩, hidNotErase⟩
      · intro x hx
        exact ⟨fun hm => (hfree x hx).1 (List.mem_of_mem_erase hm), (hfree x hx).2⟩
      · intro x hx
        exact hinuse x (List.mem_of_mem_erase hx)
  · simp [release, hin, hwfOrig]

theorem duplicate_release_idempotent (cap : Nat) (s : PoolState) (id : Nat) (hwf : wf s) :
    release cap (release cap s id) id = release cap s id ∧ wf (release cap s id) := by
  obtain ⟨hwf1, hnotIn⟩ := release_preserves_wf cap s id hwf
  have hnoop : ∀ (r : PoolState), id ∉ r.inUse → release cap r id = r := by
    intro r hn
    unfold release
    simp [hn]
  exact ⟨hnoop (release cap s id) hnotIn, hwf1⟩

def acquireN : Nat → PoolState → PoolState × List Nat
  | 0, s => (s, [])
  | n + 1, s =>
    let (s1, id) := acquire s
    let (s2, ids) := acquireN n s1
    (s2, id :: ids)

theorem acquire_inUse_superset (s : PoolState) (x : Nat) (hx : x ∈ s.inUse) :
    x ∈ (acquire s).1.inUse := by
  cases hf : s.free <;> simp [acquire, hf, hx]

theorem acquireN_inUse_superset :
    ∀ (n : Nat) (s : PoolState) (x : Nat), x ∈ s.inUse → x ∈ (acquireN n s).1.inUse
  | 0, _, _, hx => hx
  | n + 1, s, x, hx =>
    acquireN_inUse_superset n (acquire s).1 x (acquire_inUse_superset s x hx)

theorem acquireN_wf_and_nodup :
    ∀ (n : Nat) (s : PoolState), wf s →
      let (s', ids) := acquireN n s
      wf s' ∧ ids.Nodup ∧ (∀ id ∈ ids, id ∈ s'.inUse ∧ id ∉ s.inUse)
  | 0, s, hwf => by simp [acquireN, hwf]
  | n + 1, s, hwf => by
    obtain ⟨hwf1, hidIn1, hidNot0⟩ := acquire_preserves_wf_and_disjoint s hwf
    obtain ⟨hwf2, hnodup2, hmem2⟩ := acquireN_wf_and_nodup n (acquire s).1 hwf1
    dsimp only [acquireN]
    refine ⟨hwf2, List.nodup_cons.mpr ⟨?_, hnodup2⟩, ?_⟩
    · intro hidInIds
      exact (hmem2 (acquire s).2 hidInIds).2 hidIn1
    · intro x hx
      rcases List.mem_cons.mp hx with rfl | hx'
      · exact ⟨acquireN_inUse_superset n (acquire s).1 (acquire s).2 hidIn1, hidNot0⟩
      · refine ⟨(hmem2 x hx').1, fun hx0 => (hmem2 x hx').2 (acquire_inUse_superset s x hx0)⟩

theorem warm_pool_reentrant_zero_alloc :
    ∀ (d : Nat) (s : PoolState), d ≤ s.free.length →
      (acquireN d s).1.nextFresh = s.nextFresh ∧
        (acquireN d s).1.free.length = s.free.length - d
  | 0, s, _ => by simp [acquireN]
  | d + 1, s, hd => by
    cases hf : s.free with
    | nil => simp [hf] at hd
    | cons id rest =>
      have hd' : d ≤ rest.length := by simp [hf] at hd; omega
      have ih := warm_pool_reentrant_zero_alloc d { free := rest, inUse := id :: s.inUse, nextFresh := s.nextFresh } hd'
      simpa [acquireN, acquire, hf] using ih

structure ScopedCursor where
  depth : Nat
  allocated : Nat
  activeSubLevels : List (Option Nat)
  deriving DecidableEq

def enterScope (c : ScopedCursor) : ScopedCursor :=
  { c with depth := c.depth + 1, activeSubLevels := none :: c.activeSubLevels }

def exitScope (c : ScopedCursor) : ScopedCursor :=
  { c with depth := c.depth - 1, activeSubLevels := c.activeSubLevels.tail }

def setActiveSubLevel (c : ScopedCursor) (id : Nat) : ScopedCursor :=
  match c.activeSubLevels with
  | _ :: rest => { c with activeSubLevels := some id :: rest }
  | [] => c

def currentActiveSubLevel (c : ScopedCursor) : Option Nat :=
  c.activeSubLevels.head? |>.join

def touchFrame (c : ScopedCursor) : ScopedCursor × Nat :=
  let idx := c.depth - 1
  ({ c with allocated := max c.allocated (idx + 1) }, idx)

def runScopedBody {α ε : Type} (c : ScopedCursor) (body : ScopedCursor → Except ε (ScopedCursor × α))
    (_hbal : ∀ cIn, match body cIn with
      | .ok (cOut, _) => cOut.depth = cIn.depth ∧ cOut.activeSubLevels.tail = cIn.activeSubLevels.tail
      | .error _ => True) : ScopedCursor × Except ε α :=
  let entered := enterScope c
  match body entered with
  | .ok (cOut, v) => (exitScope cOut, .ok v)
  | .error e => (exitScope entered, .error e)

theorem runScopedBody_restores_frame_on_ok_and_error {α ε : Type} (c : ScopedCursor)
    (body : ScopedCursor → Except ε (ScopedCursor × α))
    (hbal : ∀ cIn, match body cIn with
      | .ok (cOut, _) => cOut.depth = cIn.depth ∧ cOut.activeSubLevels.tail = cIn.activeSubLevels.tail
      | .error _ => True) :
    let (c', _) := runScopedBody c body hbal
    c'.depth = c.depth ∧ c'.activeSubLevels = c.activeSubLevels := by
  dsimp only [runScopedBody]
  have hb := hbal (enterScope c)
  cases hres : body (enterScope c) with
  | error e =>
    simp [enterScope, exitScope]
  | ok pair =>
    rcases pair with ⟨cOut, v⟩
    rw [hres] at hb
    simp only [exitScope, enterScope] at hb ⊢
    exact ⟨by omega, hb.2⟩

structure ThreadScopedWorkspace where
  ownerThread : Nat
  owner : ScopedCursor
  foreign : Nat → ScopedCursor

def enterThreadWorkspace (w : ThreadScopedWorkspace) (t : Nat) : ThreadScopedWorkspace :=
  if t = w.ownerThread then { w with owner := enterScope w.owner }
  else { w with foreign := fun k => if k = t then enterScope (w.foreign k) else w.foreign k }

def exitThreadWorkspace (w : ThreadScopedWorkspace) (t : Nat) : ThreadScopedWorkspace :=
  if t = w.ownerThread then { w with owner := exitScope w.owner }
  else { w with foreign := fun k => if k = t then exitScope (w.foreign k) else w.foreign k }

theorem foreign_thread_preserves_owner_workspace (w : ThreadScopedWorkspace) (t : Nat)
    (hforeign : t ≠ w.ownerThread) :
    (enterThreadWorkspace w t).owner = w.owner ∧
    (exitThreadWorkspace (enterThreadWorkspace w t) t).owner = w.owner := by
  simp [enterThreadWorkspace, exitThreadWorkspace, hforeign]

theorem enter_exit_balanced (c : ScopedCursor) :
    let c' := exitScope (enterScope c)
    c'.depth = c.depth ∧ c'.activeSubLevels = c.activeSubLevels := by
  simp [enterScope, exitScope]

theorem nested_scope_preserves_outer_sublevel (c : ScopedCursor) (outerId innerId : Nat) :
    let outer := setActiveSubLevel (enterScope c) outerId
    let afterInner := exitScope (setActiveSubLevel (enterScope outer) innerId)
    currentActiveSubLevel afterInner = some outerId := by
  simp [enterScope, exitScope, setActiveSubLevel, currentActiveSubLevel]

theorem nested_frames_disjoint (c : ScopedCursor) (extra : Nat) :
    let outer := enterScope c
    let inner := { outer with depth := outer.depth + 1 + extra }
    (touchFrame outer).2 ≠ (touchFrame inner).2 := by
  simp [enterScope, touchFrame]
  omega

theorem warm_scope_zero_alloc (c : ScopedCursor) (hwarm : c.depth ≤ c.allocated) (hpos : 0 < c.depth) :
    (touchFrame c).1.allocated = c.allocated := by
  simp only [touchFrame]
  omega

-- Independent cursor state per `iterator()` call on `SparseBlockPositions`.
structure SparseCursor (α : Type) where
  snapshot : List α
  index : Nat
  deriving DecidableEq

def openCursor {α : Type} (items : List α) : SparseCursor α := ⟨items, 0⟩

def stepCursor {α : Type} (c : SparseCursor α) : Option (α × SparseCursor α) :=
  match c.snapshot[c.index]? with
  | some v => some (v, { c with index := c.index + 1 })
  | none => none

def drainCursor {α : Type} (fuel : Nat) (c : SparseCursor α) : List α :=
  match fuel with
  | 0 => []
  | f + 1 =>
    match stepCursor c with
    | none => []
    | some (v, c') => v :: drainCursor f c'

theorem overlapping_cursors_independent {α : Type} (a b : α) :
    let c1 := openCursor [a, b]
    let step1 := stepCursor c1
    let c2 := openCursor [a, b]
    let drained2 := drainCursor 3 c2
    drained2 = [a, b] ∧
      (step1.bind fun (first, c1Next) => some (first, drainCursor 3 c1Next)) = some (a, [b]) :=
  ⟨rfl, rfl⟩

end SableBetterTpsVerify.WorkspaceSlot

namespace SableBetterTpsVerify.EntityCollisionPrune

-- Pure-kernel 32-bit signed `int` (`BitVec 32`) arithmetic safety.
def int32Min : BitVec 32 := 0x80000000#32
def int32Max : BitVec 32 := 0x7FFFFFFF#32

def clampAxis32 (qLo qHi bLo bHi : BitVec 32) : BitVec 32 × BitVec 32 :=
  let lo := if BitVec.slt qLo bLo then bLo else qLo
  let hi := if BitVec.slt bHi qHi then bHi else qHi
  (lo, hi)

private theorem toInt_bounds_32 (x : BitVec 32) :
    -2147483648 ≤ x.toInt ∧ x.toInt ≤ 2147483647 := by
  have hx := x.isLt
  simp only [BitVec.toInt_eq_toNat_cond]
  omega

theorem sentinel_empty_sgt_no_overflow (qLo qHi : BitVec 32) :
    let (lo, hi) := clampAxis32 qLo qHi int32Max int32Min
    BitVec.slt hi lo = true := by
  have h1 := toInt_bounds_32 qLo
  have h2 := toInt_bounds_32 qHi
  have hMin : int32Min.toInt = -2147483648 := rfl
  have hMax : int32Max.toInt = 2147483647 := rfl
  dsimp only [clampAxis32]
  cases hA : BitVec.slt qLo int32Max <;> cases hB : BitVec.slt int32Min qHi <;>
    simp only [Bool.false_eq_true, ↓reduceIte, BitVec.slt_eq_decide,
      decide_eq_true_eq, decide_eq_false_iff_not, hMin, hMax] at hA hB ⊢ <;>
    omega

def satSub1_32 (x : BitVec 32) : BitVec 32 :=
  if x == int32Min then int32Min else x - 1#32

def satAdd1_32 (x : BitVec 32) : BitVec 32 :=
  if x == int32Max then int32Max else x + 1#32

private theorem satSub1_toInt (x : BitVec 32) :
    (satSub1_32 x).toInt = max (-2147483648) (x.toInt - 1) := by
  unfold satSub1_32 int32Min
  have hx := x.isLt
  by_cases h : x = 0x80000000#32
  · subst h; decide
  · have hbeq : (x == 0x80000000#32) = false := beq_false_of_ne h
    have hne : x.toNat ≠ 2147483648 := fun hn => h (BitVec.eq_of_toNat_eq hn)
    simp only [hbeq, Bool.false_eq_true, ↓reduceIte, BitVec.toInt_eq_toNat_cond,
      BitVec.toNat_sub, BitVec.toNat_ofNat]
    omega

private theorem satAdd1_toInt (x : BitVec 32) :
    (satAdd1_32 x).toInt = min 2147483647 (x.toInt + 1) := by
  unfold satAdd1_32 int32Max
  have hx := x.isLt
  by_cases h : x = 0x7FFFFFFF#32
  · subst h; decide
  · have hbeq : (x == 0x7FFFFFFF#32) = false := beq_false_of_ne h
    have hne : x.toNat ≠ 2147483647 := fun hn => h (BitVec.eq_of_toNat_eq hn)
    simp only [hbeq, Bool.false_eq_true, ↓reduceIte, BitVec.toInt_eq_toNat_cond,
      BitVec.toNat_add, BitVec.toNat_ofNat]
    omega

theorem saturatePad32_valid_and_covers (trajLo trajHi subLo subHi p : BitVec 32)
    (hvalid : BitVec.sle subLo subHi = true)
    (hlo : BitVec.sle trajLo subLo = true)
    (hhi : BitVec.sle subHi trajHi = true) :
    let padLo := satSub1_32 trajLo
    let padHi := satAdd1_32 trajHi
    BitVec.sle padLo padHi = true ∧
      ((BitVec.sle (satSub1_32 subLo) p && BitVec.sle p (satAdd1_32 subHi)) = true →
        (BitVec.sle padLo p && BitVec.sle p padHi) = true) := by
  have htLo := toInt_bounds_32 trajLo
  have htHi := toInt_bounds_32 trajHi
  have hsLo := toInt_bounds_32 subLo
  have hsHi := toInt_bounds_32 subHi
  have hp := toInt_bounds_32 p
  simp only [BitVec.sle_eq_decide, Bool.and_eq_true, decide_eq_true_eq,
    satSub1_toInt, satAdd1_toInt] at hvalid hlo hhi ⊢
  omega

theorem chunkEnd_no_overflow (x : BitVec 32) :
    let cx := x.sshiftRight 4
    let chunkEnd := (cx <<< 4) ||| 15#32
    BitVec.sle x chunkEnd = true ∧ chunkEnd.sshiftRight 4 = cx ∧ (chunkEnd &&& 15#32) = 15#32 := by
  dsimp only
  have hx := x.isLt
  have hcxLt := (x.sshiftRight 4).isLt
  have hcxInt : (x.sshiftRight 4).toInt = x.toInt / 16 := by
    rw [BitVec.toInt_sshiftRight, Int.shiftRight_eq_div_pow]
    rfl
  have handZero : ((x.sshiftRight 4) <<< 4) &&& 15#32 = 0#32 := by
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_and, show (15#32).toNat = 2 ^ 4 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod]
    simp only [BitVec.toNat_shiftLeft, BitVec.toNat_ofNat, Nat.shiftLeft_eq]
    omega
  rw [← BitVec.add_eq_or_of_and_eq_zero _ _ handZero]
  refine ⟨?_, BitVec.eq_of_toInt_eq ?_, BitVec.eq_of_toNat_eq ?_⟩
  · simp only [BitVec.sle_eq_decide, decide_eq_true_eq]
    simp only [BitVec.toInt_eq_toNat_cond, BitVec.toNat_add, BitVec.toNat_shiftLeft,
      BitVec.toNat_ofNat, Nat.shiftLeft_eq] at hcxInt ⊢
    omega
  · rw [BitVec.toInt_sshiftRight, Int.shiftRight_eq_div_pow]
    simp only [BitVec.toInt_eq_toNat_cond, BitVec.toNat_add, BitVec.toNat_shiftLeft,
      BitVec.toNat_ofNat, Nat.shiftLeft_eq] at hcxInt ⊢
    omega
  · rw [BitVec.toNat_and, show (15#32).toNat = 2 ^ 4 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod]
    simp only [BitVec.toNat_add, BitVec.toNat_shiftLeft, BitVec.toNat_ofNat, Nat.shiftLeft_eq]
    omega

-- Closed-interval enumeration terminating on `hi - cur` without incrementing past `hi` (safe at `Integer.MAX_VALUE`).
def closedRange (cur hi : Int) : List Int :=
  if _h : cur ≤ hi then
    if cur = hi then [cur]
    else cur :: closedRange (cur + 1) hi
  else []
termination_by (hi - cur).toNat
decreasing_by omega

theorem closedRange_singleton_int32Max :
    closedRange int32Max.toInt int32Max.toInt = [int32Max.toInt] := by
  unfold closedRange
  simp

private theorem mem_closedRange_aux (n : Nat) :
    ∀ (x cur hi : Int), (hi - cur).toNat ≤ n → (x ∈ closedRange cur hi ↔ cur ≤ x ∧ x ≤ hi) := by
  induction n with
  | zero =>
    intro x cur hi hn
    rw [closedRange]
    by_cases hle : cur ≤ hi
    · have heq : cur = hi := by omega
      subst heq
      simp only [Int.le_refl, ↓reduceDIte, ↓reduceIte, List.mem_singleton]
      omega
    · simp only [hle, ↓reduceDIte, List.not_mem_nil, false_iff]
      omega
  | succ n ih =>
    intro x cur hi hn
    rw [closedRange]
    by_cases hle : cur ≤ hi
    · by_cases heq : cur = hi
      · subst heq
        simp only [Int.le_refl, ↓reduceDIte, ↓reduceIte, List.mem_singleton]
        omega
      · simp only [hle, ↓reduceDIte, heq, ↓reduceIte, List.mem_cons, ih x (cur + 1) hi (by omega)]
        omega
    · simp only [hle, ↓reduceDIte, List.not_mem_nil, false_iff]
      omega

theorem mem_closedRange_iff (x cur hi : Int) :
    x ∈ closedRange cur hi ↔ cur ≤ x ∧ x ≤ hi :=
  mem_closedRange_aux (hi - cur).toNat x cur hi (Nat.le_refl _)

private theorem closedRange_split_aux (n : Nat) :
    ∀ (lo mid hi : Int), (mid - lo).toNat ≤ n → lo ≤ mid → mid < hi →
      closedRange lo hi = closedRange lo mid ++ closedRange (mid + 1) hi := by
  induction n with
  | zero =>
    intro lo mid hi hn h1 h2
    have heq : lo = mid := by omega
    subst heq
    conv => lhs; rw [closedRange]
    conv => rhs; rw [closedRange]
    have hle : lo ≤ hi := by omega
    have hne : lo ≠ hi := by omega
    simp [hle, hne]
  | succ n ih =>
    intro lo mid hi hn h1 h2
    by_cases heq : lo = mid
    · subst heq
      conv => lhs; rw [closedRange]
      conv => rhs; rw [closedRange]
      have hle : lo ≤ hi := by omega
      have hne : lo ≠ hi := by omega
      simp [hle, hne]
    · conv => lhs; rw [closedRange]
      conv => rhs; rw [closedRange]
      have hleHi : lo ≤ hi := by omega
      have hneHi : lo ≠ hi := by omega
      simp only [hleHi, ↓reduceDIte, hneHi, ↓reduceIte, h1, heq, List.cons_append, List.cons.injEq, true_and]
      exact ih (lo + 1) mid hi (by omega) (by omega) h2

theorem closedRange_split (lo mid hi : Int) (h1 : lo ≤ mid) (h2 : mid < hi) :
    closedRange lo hi = closedRange lo mid ++ closedRange (mid + 1) hi :=
  closedRange_split_aux (mid - lo).toNat lo mid hi (Nat.le_refl _) h1 h2

-- Chunk-jumping 1D row scanner matching `SubLevelVoxelScan.collectNonAir`'s `while (x <= maxX)` loop.
def chunkJumpRow (cur maxX : Int) (secEmpty : Int → Bool) (isAirX : Int → Bool) : List Int :=
  if _h : cur ≤ maxX then
    let cx := cur / 16
    let chunkEnd := min maxX (cx * 16 + 15)
    let seg := if secEmpty cx then [] else (closedRange cur chunkEnd).filter (fun x => !isAirX x)
    if chunkEnd = maxX then seg
    else seg ++ chunkJumpRow (chunkEnd + 1) maxX secEmpty isAirX
  else []
termination_by (maxX - cur).toNat
decreasing_by
  dsimp only [cx, chunkEnd] at *
  omega

private theorem chunkJumpRow_eq_aux (n : Nat) :
    ∀ (cur maxX : Int) (secEmpty isAirX : Int → Bool),
      (maxX - cur).toNat ≤ n →
      (∀ cx x, x / 16 = cx → secEmpty cx = true → isAirX x = true) →
      chunkJumpRow cur maxX secEmpty isAirX = (closedRange cur maxX).filter (fun x => !isAirX x) := by
  induction n with
  | zero =>
    intro cur maxX secEmpty isAirX hn hsec
    rw [chunkJumpRow]
    by_cases hle : cur ≤ maxX
    · have heq : cur = maxX := by omega
      subst heq
      have hce : min cur (cur / 16 * 16 + 15) = cur := by omega
      simp only [Int.le_refl, ↓reduceDIte]
      change (if min cur (cur / 16 * 16 + 15) = cur then
          if secEmpty (cur / 16) = true then []
          else (closedRange cur (min cur (cur / 16 * 16 + 15))).filter (fun x => !isAirX x)
        else _) = _
      rw [hce]
      simp only [↓reduceIte]
      cases hs : secEmpty (cur / 16) with
      | false => simp
      | true =>
        simp only [↓reduceIte]
        symm
        rw [List.filter_eq_nil_iff]
        intro x hx
        rw [mem_closedRange_iff] at hx
        have hxEq : x = cur := by omega
        subst hxEq
        simp [hsec (x / 16) x rfl hs]
    · simp only [hle, ↓reduceDIte]
      rw [closedRange]
      simp [hle]
  | succ n ih =>
    intro cur maxX secEmpty isAirX hn hsec
    rw [chunkJumpRow]
    by_cases hle : cur ≤ maxX
    · simp only [hle, ↓reduceDIte]
      let cx := cur / 16
      let chunkEnd := min maxX (cx * 16 + 15)
      have hseg : (if secEmpty cx = true then [] else (closedRange cur chunkEnd).filter (fun x => !isAirX x)) =
          (closedRange cur chunkEnd).filter (fun x => !isAirX x) := by
        cases hs : secEmpty cx with
        | false => simp
        | true =>
          simp only [↓reduceIte]
          symm
          rw [List.filter_eq_nil_iff]
          intro x hx
          rw [mem_closedRange_iff] at hx
          have hdiv : x / 16 = cx := by dsimp only [cx, chunkEnd] at *; omega
          simp [hsec cx x hdiv hs]
      change (if chunkEnd = maxX then
          if secEmpty cx = true then [] else (closedRange cur chunkEnd).filter (fun x => !isAirX x)
        else
          (if secEmpty cx = true then [] else (closedRange cur chunkEnd).filter (fun x => !isAirX x)) ++
            chunkJumpRow (chunkEnd + 1) maxX secEmpty isAirX) = _
      by_cases hend : chunkEnd = maxX
      · simp only [hend, ↓reduceIte]
        rw [← hend, hseg]
      · simp only [hend, ↓reduceIte]
        have h1 : cur ≤ chunkEnd := by dsimp only [cx, chunkEnd] at *; omega
        have h2 : chunkEnd < maxX := by dsimp only [cx, chunkEnd] at *; omega
        have hdec : (maxX - (chunkEnd + 1)).toNat ≤ n := by dsimp only [cx, chunkEnd] at *; omega
        rw [hseg, ih (chunkEnd + 1) maxX secEmpty isAirX hdec hsec,
            ← List.filter_append, ← closedRange_split cur chunkEnd maxX h1 h2]
    · simp only [hle, ↓reduceDIte]
      rw [closedRange]
      simp [hle]

theorem chunkJumpRow_eq_filter_closedRange (cur maxX : Int) (secEmpty : Int → Bool) (isAirX : Int → Bool)
    (hsec : ∀ cx x, x / 16 = cx → secEmpty cx = true → isAirX x = true) :
    chunkJumpRow cur maxX secEmpty isAirX = (closedRange cur maxX).filter (fun x => !isAirX x) :=
  chunkJumpRow_eq_aux (maxX - cur).toNat cur maxX secEmpty isAirX (Nat.le_refl _) hsec

structure Pos3 where
  x : Int
  y : Int
  z : Int
  deriving DecidableEq

structure Box3 where
  minX : Int
  minY : Int
  minZ : Int
  maxX : Int
  maxY : Int
  maxZ : Int
  deriving DecidableEq

def Box3.contains (b : Box3) (p : Pos3) : Bool :=
  decide (b.minX ≤ p.x ∧ p.x ≤ b.maxX ∧ b.minY ≤ p.y ∧ p.y ≤ b.maxY ∧ b.minZ ≤ p.z ∧ p.z ≤ b.maxZ)

def Box3.isEmpty (b : Box3) : Bool :=
  decide (b.minX > b.maxX ∨ b.minY > b.maxY ∨ b.minZ > b.maxZ)

def Box3.subset (a b : Box3) : Prop :=
  b.minX ≤ a.minX ∧ a.maxX ≤ b.maxX ∧
    b.minY ≤ a.minY ∧ a.maxY ≤ b.maxY ∧
    b.minZ ≤ a.minZ ∧ a.maxZ ≤ b.maxZ

def Box3.clamp (a b : Box3) : Box3 :=
  { minX := max a.minX b.minX
    minY := max a.minY b.minY
    minZ := max a.minZ b.minZ
    maxX := min a.maxX b.maxX
    maxY := min a.maxY b.maxY
    maxZ := min a.maxZ b.maxZ }

def occupiedWithin (isAir : Pos3 → Bool) (b : Box3) : Prop :=
  ∀ p, isAir p = false → b.contains p = true

theorem sentinel_empty_clamps_to_empty (q b : Box3) (hb : b.isEmpty = true) :
    (q.clamp b).isEmpty = true := by
  dsimp only [Box3.isEmpty, Box3.clamp] at hb ⊢
  simp only [gt_iff_lt, decide_eq_true_eq] at hb ⊢
  omega

theorem empty_box_contains_nothing (b : Box3) (p : Pos3) (he : b.isEmpty = true) :
    b.contains p = false := by
  dsimp only [Box3.isEmpty, Box3.contains] at he ⊢
  simp only [gt_iff_lt, decide_eq_true_eq, decide_eq_false_iff_not] at he ⊢
  omega

theorem clamp_contains_iff (a b : Box3) (p : Pos3) :
    (a.clamp b).contains p = (a.contains p && b.contains p) := by
  by_cases ha : a.contains p = true
  · by_cases hb : b.contains p = true
    · simp only [ha, hb, Bool.and_self]
      dsimp only [Box3.contains, Box3.clamp] at ha hb ⊢
      simp only [decide_eq_true_eq] at ha hb ⊢
      omega
    · simp only [Bool.not_eq_true] at hb
      simp only [ha, hb, Bool.and_false]
      dsimp only [Box3.contains, Box3.clamp] at ha hb ⊢
      simp only [decide_eq_true_eq, decide_eq_false_iff_not] at ha hb ⊢
      omega
  · simp only [Bool.not_eq_true] at ha
    simp only [ha, Bool.false_and]
    dsimp only [Box3.contains, Box3.clamp] at ha ⊢
    simp only [decide_eq_false_iff_not] at ha ⊢
    omega

theorem clamp_preserves_nonAir (isAir : Pos3 → Bool) (q b : Box3)
    (hocc : occupiedWithin isAir b) (p : Pos3) :
    ((q.clamp b).contains p && !isAir p) = (q.contains p && !isAir p) := by
  cases hair : isAir p with
  | true => simp
  | false =>
    have hb : b.contains p = true := hocc p hair
    rw [clamp_contains_iff, hb]
    simp

def effectivePlotBound (isClientSide : Bool) (serverPlotBox query : Box3) : Box3 :=
  if isClientSide then query else query.clamp serverPlotBox

theorem client_ignores_unmaintained_plot_bound (isAir : Pos3 → Bool)
    (isClientSide : Bool) (serverPlotBox query : Box3)
    (hserver : isClientSide = false → occupiedWithin isAir serverPlotBox) (p : Pos3) :
    ((effectivePlotBound isClientSide serverPlotBox query).contains p && !isAir p) =
      (query.contains p && !isAir p) := by
  cases isClientSide with
  | true => rfl
  | false =>
    simpa [effectivePlotBound] using clamp_preserves_nonAir isAir query serverPlotBox (hserver rfl) p

-- Executable 3D `stockBetweenClosed` and chunk-jumping `sparseCollectNonAir` (matching z -> y -> x traversal order).
def stockBetweenClosed (b : Box3) : List Pos3 :=
  (closedRange b.minZ b.maxZ).flatMap fun z =>
    (closedRange b.minY b.maxY).flatMap fun y =>
      (closedRange b.minX b.maxX).map fun x => ⟨x, y, z⟩

theorem mem_stockBetweenClosed_iff (b : Box3) (p : Pos3) :
    p ∈ stockBetweenClosed b ↔ b.contains p = true := by
  simp only [stockBetweenClosed, List.mem_flatMap, List.mem_map, mem_closedRange_iff,
    Box3.contains, decide_eq_true_eq]
  constructor
  · rintro ⟨z, hz, y, hy, x, hx, rfl⟩
    exact ⟨hx.1, hx.2, hy.1, hy.2, hz.1, hz.2⟩
  · rintro ⟨hx1, hx2, hy1, hy2, hz1, hz2⟩
    exact ⟨p.z, ⟨hz1, hz2⟩, p.y, ⟨hy1, hy2⟩, p.x, ⟨hx1, hx2⟩, by cases p; rfl⟩

def sparseCollectBox (b : Box3) (secEmpty : Int → Int → Int → Bool) (isAir : Pos3 → Bool) : List Pos3 :=
  (closedRange b.minZ b.maxZ).flatMap fun z =>
    (closedRange b.minY b.maxY).flatMap fun y =>
      (chunkJumpRow b.minX b.maxX (fun cx => secEmpty cx (y / 16) (z / 16)) (fun x => isAir ⟨x, y, z⟩)).map
        fun x => ⟨x, y, z⟩

theorem sparseCollectBox_eq_filter_stock (b : Box3)
    (secEmpty : Int → Int → Int → Bool) (isAir : Pos3 → Bool)
    (hempty : ∀ p, secEmpty (p.x / 16) (p.y / 16) (p.z / 16) = true → isAir p = true) :
    sparseCollectBox b secEmpty isAir = (stockBetweenClosed b).filter (fun p => !isAir p) := by
  unfold sparseCollectBox stockBetweenClosed
  rw [List.filter_flatMap]
  congr 1; funext z
  rw [List.filter_flatMap]
  congr 1; funext y
  rw [chunkJumpRow_eq_filter_closedRange b.minX b.maxX
    (fun cx => secEmpty cx (y / 16) (z / 16))
    (fun x => isAir ⟨x, y, z⟩)
    (fun cx x hcx hs => hempty ⟨x, y, z⟩ (hcx ▸ hs))]
  rw [List.filter_map]
  rfl

def sparseCollectNonAir (isClientSide : Bool) (serverPlotBox query : Box3)
    (secEmpty : Int → Int → Int → Bool) (isAir : Pos3 → Bool) : List Pos3 :=
  let clamped := effectivePlotBound isClientSide serverPlotBox query
  if clamped.isEmpty then []
  else sparseCollectBox clamped secEmpty isAir

private theorem filter_closedRange_clamp_eq (qLo qHi cLo cHi : Int) (nonAir : Int → Bool)
    (hcLo : qLo ≤ cLo) (hcHi : cHi ≤ qHi) (hvalid : cLo ≤ cHi)
    (hout : ∀ x, qLo ≤ x ∧ x ≤ qHi → nonAir x = true → cLo ≤ x ∧ x ≤ cHi) :
    (closedRange cLo cHi).filter nonAir = (closedRange qLo qHi).filter nonAir := by
  have hleft : (closedRange qLo (cLo - 1)).filter nonAir = [] := by
    rw [List.filter_eq_nil_iff]
    intro x hx
    rw [mem_closedRange_iff] at hx
    cases hna : nonAir x with
    | false => simp
    | true =>
      have := hout x ⟨hx.1, by omega⟩ hna
      omega
  have hright : (closedRange (cHi + 1) qHi).filter nonAir = [] := by
    rw [List.filter_eq_nil_iff]
    intro x hx
    rw [mem_closedRange_iff] at hx
    cases hna : nonAir x with
    | false => simp
    | true =>
      have := hout x ⟨by omega, hx.2⟩ hna
      omega
  by_cases h1 : qLo < cLo
  · rw [closedRange_split qLo (cLo - 1) qHi (by omega) (by omega), List.filter_append, hleft, List.nil_append]
    have hrem : cLo - 1 + 1 = cLo := by omega
    rw [hrem]
    by_cases h2 : cHi < qHi
    · rw [closedRange_split cLo cHi qHi hvalid h2, List.filter_append, hright, List.append_nil]
    · have heq : qHi = cHi := by omega
      rw [heq]
  · have heq1 : qLo = cLo := by omega
    subst heq1
    by_cases h2 : cHi < qHi
    · rw [closedRange_split qLo cHi qHi hvalid h2, List.filter_append, hright, List.append_nil]
    · have heq2 : qHi = cHi := by omega
      rw [heq2]

private theorem flatMap_congr_mem {α β : Type} {f g : α → List β} :
    ∀ {xs : List α}, (∀ x ∈ xs, f x = g x) → xs.flatMap f = xs.flatMap g
  | [], _ => rfl
  | x :: xs, h => by
    simp only [List.flatMap_cons, h x List.mem_cons_self,
      flatMap_congr_mem (fun y hy => h y (List.mem_cons_of_mem x hy))]

theorem sparseCollectNonAir_eq_stockBetweenClosed_nonAir
    (isClientSide : Bool) (serverPlotBox query : Box3)
    (secEmpty : Int → Int → Int → Bool) (isAir : Pos3 → Bool)
    (hserver : isClientSide = false → occupiedWithin isAir serverPlotBox)
    (hempty : ∀ p, secEmpty (p.x / 16) (p.y / 16) (p.z / 16) = true → isAir p = true) :
    sparseCollectNonAir isClientSide serverPlotBox query secEmpty isAir =
      (stockBetweenClosed query).filter (fun p => !isAir p) := by
  cases isClientSide with
  | true =>
    unfold sparseCollectNonAir effectivePlotBound
    simp only [↓reduceIte]
    cases hem : query.isEmpty with
    | true =>
      simp only [↓reduceIte]
      symm
      rw [List.filter_eq_nil_iff]
      intro p hp
      have hqp : query.contains p = true := (mem_stockBetweenClosed_iff query p).mp hp
      rw [empty_box_contains_nothing query p hem] at hqp
      contradiction
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte]
      exact sparseCollectBox_eq_filter_stock query secEmpty isAir hempty
  | false =>
    unfold sparseCollectNonAir
    let clamped := effectivePlotBound false serverPlotBox query
    change (if clamped.isEmpty = true then [] else sparseCollectBox clamped secEmpty isAir) =
      (stockBetweenClosed query).filter (fun p => !isAir p)
    have hpres : ∀ p, (clamped.contains p && !isAir p) = (query.contains p && !isAir p) :=
      client_ignores_unmaintained_plot_bound isAir false serverPlotBox query hserver
    cases hem : clamped.isEmpty with
    | true =>
      simp only [↓reduceIte]
      symm
      rw [List.filter_eq_nil_iff]
      intro p hp
      have hqp : query.contains p = true := (mem_stockBetweenClosed_iff query p).mp hp
      have hcp : clamped.contains p = false := empty_box_contains_nothing clamped p hem
      have hp_eq := hpres p
      rw [hcp, hqp] at hp_eq
      cases hair : isAir p <;> simp [hair] at hp_eq ⊢
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte]
      rw [sparseCollectBox_eq_filter_stock clamped secEmpty isAir hempty]
      have hvalid : clamped.minX ≤ clamped.maxX ∧ clamped.minY ≤ clamped.maxY ∧ clamped.minZ ≤ clamped.maxZ := by
        dsimp only [Box3.isEmpty] at hem
        simp only [gt_iff_lt, decide_eq_false_iff_not] at hem
        omega
      have hcBounds :
          query.minX ≤ clamped.minX ∧ clamped.maxX ≤ query.maxX ∧
          query.minY ≤ clamped.minY ∧ clamped.maxY ≤ query.maxY ∧
          query.minZ ≤ clamped.minZ ∧ clamped.maxZ ≤ query.maxZ := by
        dsimp only [clamped, effectivePlotBound, Box3.clamp]
        simp only [Bool.false_eq_true, ↓reduceIte]
        omega
      unfold stockBetweenClosed
      rw [List.filter_flatMap, List.filter_flatMap]
      have hrow : ∀ z, query.minZ ≤ z ∧ z ≤ query.maxZ →
          ((closedRange clamped.minY clamped.maxY).flatMap fun y =>
            (closedRange clamped.minX clamped.maxX).map fun x => Pos3.mk x y z).filter (fun p => !isAir p) =
          ((closedRange query.minY query.maxY).flatMap fun y =>
            (closedRange query.minX query.maxX).map fun x => Pos3.mk x y z).filter (fun p => !isAir p) := by
        intro z hz
        rw [List.filter_flatMap, List.filter_flatMap]
        have hxEq : ∀ y, query.minY ≤ y ∧ y ≤ query.maxY →
            ((closedRange clamped.minX clamped.maxX).map fun x => Pos3.mk x y z).filter (fun p => !isAir p) =
            ((closedRange query.minX query.maxX).map fun x => Pos3.mk x y z).filter (fun p => !isAir p) := by
          intro y hy
          rw [List.filter_map, List.filter_map]
          congr 1
          exact filter_closedRange_clamp_eq query.minX query.maxX clamped.minX clamped.maxX
            (fun x => !isAir ⟨x, y, z⟩) hcBounds.1 hcBounds.2.1 hvalid.1 (fun x hx hna => by
              simp only [Bool.not_eq_true'] at hna
              have hqCont : query.contains ⟨x, y, z⟩ = true := by
                simp only [Box3.contains, decide_eq_true_eq]
                exact ⟨hx.1, hx.2, hy.1, hy.2, hz.1, hz.2⟩
              have hcCont : clamped.contains ⟨x, y, z⟩ = true := by
                have he := hpres ⟨x, y, z⟩
                simp [hqCont, hna] at he
                exact he
              simp only [Box3.contains, decide_eq_true_eq] at hcCont
              exact ⟨hcCont.1, hcCont.2.1⟩)
        have hmapEq : ∀ y ∈ closedRange clamped.minY clamped.maxY,
            ((closedRange clamped.minX clamped.maxX).map fun x => Pos3.mk x y z).filter (fun p => !isAir p) =
            ((closedRange query.minX query.maxX).map fun x => Pos3.mk x y z).filter (fun p => !isAir p) := by
          intro y hy
          rw [mem_closedRange_iff] at hy
          exact hxEq y ⟨by omega, by omega⟩
        rw [flatMap_congr_mem hmapEq]
        let rowY := fun y => ((closedRange query.minX query.maxX).map fun x => Pos3.mk x y z).filter (fun p => !isAir p)
        have hyOut : ∀ y, query.minY ≤ y ∧ y ≤ query.maxY → !(rowY y).isEmpty = true →
            clamped.minY ≤ y ∧ y ≤ clamped.maxY := by
          intro y hy hnonEmpty
          cases hlist : rowY y with
          | nil => simp [hlist] at hnonEmpty
          | cons p ps =>
            have hp : p ∈ rowY y := by simp [hlist]
            simp only [rowY, List.mem_filter, List.mem_map, mem_closedRange_iff, Bool.not_eq_true'] at hp
            rcases hp with ⟨⟨x, hx, rfl⟩, hair⟩
            have hqCont : query.contains ⟨x, y, z⟩ = true := by
              simp only [Box3.contains, decide_eq_true_eq]
              exact ⟨hx.1, hx.2, hy.1, hy.2, hz.1, hz.2⟩
            have hcCont : clamped.contains ⟨x, y, z⟩ = true := by
              have he := hpres ⟨x, y, z⟩
              simp [hqCont, hair] at he
              exact he
            simp only [Box3.contains, decide_eq_true_eq] at hcCont
            exact ⟨hcCont.2.2.1, hcCont.2.2.2.1⟩
        have hdropEmpty : ∀ (ys : List Int), ys.flatMap rowY = (ys.filter (fun y => !(rowY y).isEmpty)).flatMap rowY := by
          intro ys
          induction ys with
          | nil => rfl
          | cons a as ih =>
            simp only [List.flatMap_cons, List.filter_cons]
            cases hemRow : (rowY a).isEmpty with
            | true =>
              have hnil : rowY a = [] := List.isEmpty_iff.mp hemRow
              simp [hnil, ih]
            | false =>
              simp [ih]
        rw [hdropEmpty (closedRange clamped.minY clamped.maxY),
            hdropEmpty (closedRange query.minY query.maxY),
            filter_closedRange_clamp_eq query.minY query.maxY clamped.minY clamped.maxY
              (fun y => !(rowY y).isEmpty) hcBounds.2.2.1 hcBounds.2.2.2.1 hvalid.2.1 hyOut]
      have hzMapEq : ∀ z ∈ closedRange clamped.minZ clamped.maxZ,
          ((closedRange clamped.minY clamped.maxY).flatMap fun y =>
            (closedRange clamped.minX clamped.maxX).map fun x => Pos3.mk x y z).filter (fun p => !isAir p) =
          ((closedRange query.minY query.maxY).flatMap fun y =>
            (closedRange query.minX query.maxX).map fun x => Pos3.mk x y z).filter (fun p => !isAir p) := by
        intro z hz
        rw [mem_closedRange_iff] at hz
        exact hrow z ⟨by omega, by omega⟩
      rw [flatMap_congr_mem hzMapEq]
      let sliceZ := fun z =>
        ((closedRange query.minY query.maxY).flatMap fun y =>
          (closedRange query.minX query.maxX).map fun x => Pos3.mk x y z).filter (fun p => !isAir p)
      have hzOut : ∀ z, query.minZ ≤ z ∧ z ≤ query.maxZ → !(sliceZ z).isEmpty = true →
          clamped.minZ ≤ z ∧ z ≤ clamped.maxZ := by
        intro z hz hnonEmpty
        cases hlist : sliceZ z with
        | nil => simp [hlist] at hnonEmpty
        | cons p ps =>
          have hp : p ∈ sliceZ z := by simp [hlist]
          simp only [sliceZ, List.mem_filter, List.mem_flatMap, List.mem_map, mem_closedRange_iff,
            Bool.not_eq_true'] at hp
          rcases hp with ⟨⟨y, hy, x, hx, rfl⟩, hair⟩
          have hqCont : query.contains ⟨x, y, z⟩ = true := by
            simp only [Box3.contains, decide_eq_true_eq]
            exact ⟨hx.1, hx.2, hy.1, hy.2, hz.1, hz.2⟩
          have hcCont : clamped.contains ⟨x, y, z⟩ = true := by
            have he := hpres ⟨x, y, z⟩
            simp [hqCont, hair] at he
            exact he
          simp only [Box3.contains, decide_eq_true_eq] at hcCont
          exact ⟨hcCont.2.2.2.2.1, hcCont.2.2.2.2.2⟩
      have hdropZ : ∀ (zs : List Int), zs.flatMap sliceZ = (zs.filter (fun z => !(sliceZ z).isEmpty)).flatMap sliceZ := by
        intro zs
        induction zs with
        | nil => rfl
        | cons a as ih =>
          simp only [List.flatMap_cons, List.filter_cons]
          cases hemSlice : (sliceZ a).isEmpty with
          | true =>
            have hnil : sliceZ a = [] := List.isEmpty_iff.mp hemSlice
            simp [hnil, ih]
          | false =>
            simp [ih]
      rw [hdropZ (closedRange clamped.minZ clamped.maxZ),
          hdropZ (closedRange query.minZ query.maxZ),
          filter_closedRange_clamp_eq query.minZ query.maxZ clamped.minZ clamped.maxZ
            (fun z => !(sliceZ z).isEmpty) hcBounds.2.2.2.2.1 hcBounds.2.2.2.2.2 hvalid.2.2 hzOut]

-- Plot mutation version guard: if a block callback mutates the plot after `collectNonAir`, fallback reads live `stockBetweenClosed`.
def versionedCandidates (snapVersion curVersion : Nat) (cachedSparse : List Pos3) (query : Box3) : List Pos3 :=
  if curVersion = snapVersion then cachedSparse else stockBetweenClosed query

theorem versionedCandidates_sound_under_live_mutation
    (snapVersion curVersion : Nat)
    (isClientSide : Bool) (serverPlotBox query : Box3)
    (secEmptySnap : Int → Int → Int → Bool) (isAirSnap isAirNow : Pos3 → Bool)
    (hserver : isClientSide = false → occupiedWithin isAirSnap serverPlotBox)
    (hempty : ∀ p, secEmptySnap (p.x / 16) (p.y / 16) (p.z / 16) = true → isAirSnap p = true)
    (hstable : curVersion = snapVersion → isAirNow = isAirSnap) :
    let cached := sparseCollectNonAir isClientSide serverPlotBox query secEmptySnap isAirSnap
    (versionedCandidates snapVersion curVersion cached query).filter (fun p => !isAirNow p) =
      (stockBetweenClosed query).filter (fun p => !isAirNow p) := by
  intro cached
  unfold versionedCandidates
  by_cases hv : curVersion = snapVersion
  · dsimp only [cached]
    simp only [hv, ↓reduceIte, hstable hv]
    rw [sparseCollectNonAir_eq_stockBetweenClosed_nonAir isClientSide serverPlotBox query secEmptySnap isAirSnap hserver hempty,
      List.filter_filter]
    simp
  · simp [hv]

/-- Lexicographic `(z, y, x)` successor and mid-iteration block mutation continuation (`SparseBlockPositions.Cursor`). -/
def posLexLt (a b : Pos3) : Bool :=
  decide (a.z < b.z ∨ (a.z = b.z ∧ (a.y < b.y ∨ (a.y = b.y ∧ a.x < b.x))))

def succInBox (q : Box3) (last : Pos3) : Option Pos3 :=
  if last.x < q.maxX then some ⟨last.x + 1, last.y, last.z⟩
  else if last.y < q.maxY then some ⟨q.minX, last.y + 1, last.z⟩
  else if last.z < q.maxZ then some ⟨q.minX, q.minY, last.z + 1⟩
  else none

def enumAfterInBox (q : Box3) (last? : Option Pos3) : List Pos3 :=
  match last? with
  | none => stockBetweenClosed q
  | some last => (stockBetweenClosed q).filter (fun p => posLexLt last p)

theorem succInBox_is_least_lex_successor (q : Box3) (last p : Pos3)
    (hLastIn : q.contains last = true)
    (hPIn : q.contains p = true) :
    posLexLt last p = true ↔
      match succInBox q last with
      | none => False
      | some nxt => nxt = p ∨ posLexLt nxt p = true := by
  rcases last with ⟨lx, ly, lz⟩
  rcases p with ⟨px, py, pz⟩
  dsimp only [Box3.contains] at hLastIn hPIn
  simp only [decide_eq_true_eq] at hLastIn hPIn
  dsimp only [succInBox]
  by_cases hx : lx < q.maxX
  · simp only [hx, ↓reduceIte, posLexLt, decide_eq_true_eq, Pos3.mk.injEq]
    omega
  · by_cases hy : ly < q.maxY
    · simp only [hx, ↓reduceIte, hy, posLexLt, decide_eq_true_eq, Pos3.mk.injEq]
      omega
    · by_cases hz : lz < q.maxZ
      · simp only [hx, ↓reduceIte, hy, hz, posLexLt, decide_eq_true_eq, Pos3.mk.injEq]
        omega
      · simp only [hx, ↓reduceIte, hy, hz, posLexLt, decide_eq_true_eq, iff_false]
        omega

/-- Mid-stream mutation continuation: if a callback at `last` mutates `isAirSnap` to `isAirAfter` (incrementing `curVersion`),
    switching from `sparseCollectNonAir` to lexicographic continuation strictly after `last` visits every post-mutation
    non-air position `p` (`posLexLt last p`) in `stockBetweenClosed query`! -/
def cursorRemainingAfterStep
    (snapVersion curVersion : Nat)
    (remainingSparse : List Pos3)
    (query : Box3) (lastEmitted : Option Pos3) : List Pos3 :=
  if curVersion = snapVersion then remainingSparse
  else enumAfterInBox query lastEmitted

theorem midStreamMutation_catches_newly_placed_block
    (snapVersion curVersion : Nat) (query : Box3)
    (remainingSparse : List Pos3) (last target : Pos3)
    (isAirAfter : Pos3 → Bool)
    (hMutated : curVersion ≠ snapVersion)
    (hTargetIn : query.contains target = true)
    (hAfter : posLexLt last target = true)
    (hSolidNow : isAirAfter target = false) :
    target ∈ (cursorRemainingAfterStep snapVersion curVersion remainingSparse query (some last)).filter
      (fun p => !isAirAfter p) := by
  simp only [cursorRemainingAfterStep, hMutated, ↓reduceIte, enumAfterInBox, List.mem_filter]
  exact ⟨⟨(mem_stockBetweenClosed_iff query target).mpr hTargetIn, hAfter⟩, by simp [hSolidNow]⟩

theorem midStreamMutation_matches_stock_suffix
    (snapVersion curVersion : Nat)
    (isClientSide : Bool) (serverPlotBox query : Box3)
    (secEmptySnap : Int → Int → Int → Bool) (isAirSnap isAirNow : Pos3 → Bool)
    (last : Pos3)
    (hserver : isClientSide = false → occupiedWithin isAirSnap serverPlotBox)
    (hempty : ∀ p, secEmptySnap (p.x / 16) (p.y / 16) (p.z / 16) = true → isAirSnap p = true)
    (hstable : curVersion = snapVersion → isAirNow = isAirSnap) :
    let fullSparse := sparseCollectNonAir isClientSide serverPlotBox query secEmptySnap isAirSnap
    let remSparse := fullSparse.filter (fun p => posLexLt last p)
    (cursorRemainingAfterStep snapVersion curVersion remSparse query (some last)).filter (fun p => !isAirNow p) =
      ((stockBetweenClosed query).filter (fun p => posLexLt last p)).filter (fun p => !isAirNow p) := by
  intro fullSparse remSparse
  unfold cursorRemainingAfterStep enumAfterInBox
  by_cases hv : curVersion = snapVersion
  · simp only [hv, ↓reduceIte, hstable hv]
    dsimp only [remSparse, fullSparse]
    rw [sparseCollectNonAir_eq_stockBetweenClosed_nonAir isClientSide serverPlotBox query secEmptySnap isAirSnap hserver hempty,
      List.filter_filter, List.filter_filter, List.filter_filter]
    congr 1
    funext p
    cases isAirSnap p <;> cases posLexLt last p <;> rfl
  · simp [hv]

/-- Dense-window fallback to clamped direct enumeration (`SubLevelVoxelScan` + `SparseBlockPositions.useDirectClamped`). -/
def denseOrSparseCandidates
    (useDenseDirect : Bool) (isClientSide : Bool) (serverPlotBox query : Box3)
    (secEmpty : Int → Int → Int → Bool) (isAir : Pos3 → Bool) : List Pos3 :=
  if useDenseDirect then
    stockBetweenClosed (effectivePlotBound isClientSide serverPlotBox query)
  else
    sparseCollectNonAir isClientSide serverPlotBox query secEmpty isAir

theorem denseOrSparseCandidates_preserves_exact_nonAir_stream
    (useDenseDirect isClientSide : Bool) (serverPlotBox query : Box3)
    (secEmpty : Int → Int → Int → Bool) (isAir : Pos3 → Bool)
    (hserver : isClientSide = false → occupiedWithin isAir serverPlotBox)
    (hempty : ∀ p, secEmpty (p.x / 16) (p.y / 16) (p.z / 16) = true → isAir p = true) :
    (denseOrSparseCandidates useDenseDirect isClientSide serverPlotBox query secEmpty isAir).filter (fun p => !isAir p) =
      (stockBetweenClosed query).filter (fun p => !isAir p) := by
  unfold denseOrSparseCandidates
  cases useDenseDirect with
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte]
    rw [sparseCollectNonAir_eq_stockBetweenClosed_nonAir isClientSide serverPlotBox query secEmpty isAir hserver hempty,
      List.filter_filter]
    simp
  | true =>
    simp only [↓reduceIte]
    let clamped := effectivePlotBound isClientSide serverPlotBox query
    have hEq : (stockBetweenClosed clamped).filter (fun p => !isAir p) =
        sparseCollectNonAir isClientSide serverPlotBox query (fun _ _ _ => false) isAir := by
      unfold sparseCollectNonAir
      dsimp only
      cases hEmp : clamped.isEmpty with
      | true =>
        simp only [↓reduceIte, List.filter_eq_nil_iff]
        intro p hp
        have hIn : clamped.contains p = true := (mem_stockBetweenClosed_iff clamped p).mp hp
        rw [empty_box_contains_nothing clamped p hEmp] at hIn
        cases hIn
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte]
        exact (sparseCollectBox_eq_filter_stock clamped (fun _ _ _ => false) isAir (by intro _ h; cases h)).symm
    rw [hEq]
    exact sparseCollectNonAir_eq_stockBetweenClosed_nonAir
      isClientSide serverPlotBox query (fun _ _ _ => false) isAir hserver (by intro _ h; cases h)

theorem sparse_prefilter_commutes_with_portal_cut
    (candidates : List Pos3) (portalHidden isAir : Pos3 → Bool) :
    (candidates.filter (fun p => !isAir p)).filter (fun p => !(portalHidden p || isAir p)) =
      candidates.filter (fun p => !(portalHidden p || isAir p)) := by
  rw [List.filter_filter]
  congr 1
  funext p
  cases portalHidden p <;> cases isAir p <;> rfl

-- Stock `SubLevelEntityCollision` subtracts 1 on minY (`minPos.set(minX, minY - 1, minZ)`) for tall blocks (fences/walls).
def stockSubstepBox (sub : Box3) : Box3 :=
  { sub with minY := sub.minY - 1 }

def paddedSubstepBox (sub : Box3) : Box3 :=
  { minX := sub.minX - 1
    minY := sub.minY - 1
    minZ := sub.minZ - 1
    maxX := sub.maxX + 1
    maxY := sub.maxY + 1
    maxZ := sub.maxZ + 1 }

def padTrajectoryBox (traj : Box3) : Box3 :=
  paddedSubstepBox traj

theorem stockSubstep_covered_by_padTrajectory (sub traj : Box3) (hsub : sub.subset traj)
    (p : Pos3) (hp : (stockSubstepBox sub).contains p = true) :
    (padTrajectoryBox traj).contains p = true := by
  dsimp only [Box3.subset] at hsub
  dsimp only [stockSubstepBox, padTrajectoryBox, paddedSubstepBox, Box3.contains] at hp ⊢
  simp only [decide_eq_true_eq] at hp ⊢
  omega

theorem paddedSubstep_covered_by_padTrajectory (sub : Box3) (traj : Box3) (hsub : sub.subset traj)
    (p : Pos3) (hp : (paddedSubstepBox sub).contains p = true) :
    (padTrajectoryBox traj).contains p = true := by
  dsimp only [Box3.subset] at hsub
  dsimp only [padTrajectoryBox, paddedSubstepBox, Box3.contains] at hp ⊢
  simp only [decide_eq_true_eq] at hp ⊢
  omega

theorem empty_sparseCollect_implies_query_all_air
    (isClientSide : Bool) (serverPlotBox query : Box3)
    (secEmpty : Int → Int → Int → Bool) (isAir : Pos3 → Bool)
    (hserver : isClientSide = false → occupiedWithin isAir serverPlotBox)
    (hempty : ∀ p, secEmpty (p.x / 16) (p.y / 16) (p.z / 16) = true → isAir p = true)
    (hscan : sparseCollectNonAir isClientSide serverPlotBox query secEmpty isAir = [])
    (p : Pos3) (hq : query.contains p = true) :
    isAir p = true := by
  rw [sparseCollectNonAir_eq_stockBetweenClosed_nonAir isClientSide serverPlotBox query secEmpty isAir hserver hempty,
    List.filter_eq_nil_iff] at hscan
  have hmem : p ∈ stockBetweenClosed query := (mem_stockBetweenClosed_iff query p).mpr hq
  have hnot := hscan p hmem
  cases hair : isAir p <;> simp [hair] at hnot ⊢

-- Full ordered candidate substep transition preserving `motion` (including `fma` sequence),
-- `firstCollisions` (`none` vs `some [...]`), `tracking`, and `subLevelPose` (used for next-substep hitbox yaw).
structure ShipCandidate where
  id : Nat
  isVehicle : Bool
  enormousVolume : Bool
  plotVersion : Nat
  lastPose : Nat
  logicalPose : Nat
  lerpPose : Nat → Nat
  trajBox : Box3
  substepQuery : Nat → Box3
  isClientSide : Bool
  serverPlotBox : Box3
  secEmpty : Int → Int → Int → Bool
  isAir : Pos3 → Bool

structure VerifiedEmptyEntry where
  shipId : Nat
  recordedVersion : Nat
  recordedLastPose : Nat
  recordedLogicalPose : Nat
  paddedBox : Box3
  deriving DecidableEq

def recordVerifiedEmpty (customOrientation : Bool) (trackingId : Option Nat) (c : ShipCandidate) :
    Option VerifiedEmptyEntry :=
  if customOrientation || trackingId == some c.id || c.enormousVolume then none
  else
    let padded := padTrajectoryBox c.trajBox
    if (sparseCollectNonAir c.isClientSide c.serverPlotBox padded c.secEmpty c.isAir).isEmpty then
      some ⟨c.id, c.plotVersion, c.lastPose, c.logicalPose, padded⟩
    else none

theorem tracking_never_recorded_empty (customOrientation : Bool) (tid : Nat) (c : ShipCandidate)
    (htrack : c.id = tid) :
    recordVerifiedEmpty customOrientation (some tid) c = none := by
  subst htrack
  simp [recordVerifiedEmpty]

theorem customOrientation_disables_empty_record (trackingId : Option Nat) (c : ShipCandidate) :
    recordVerifiedEmpty true trackingId c = none := by
  simp [recordVerifiedEmpty]

theorem enormous_volume_disables_empty_record (customOrientation : Bool) (trackingId : Option Nat) (c : ShipCandidate)
    (henorm : c.enormousVolume = true) :
    recordVerifiedEmpty customOrientation trackingId c = none := by
  simp [recordVerifiedEmpty, henorm]

def Box3.subsetBool (a b : Box3) : Bool :=
  decide (b.minX ≤ a.minX ∧ a.maxX ≤ b.maxX ∧
    b.minY ≤ a.minY ∧ a.maxY ≤ b.maxY ∧
    b.minZ ≤ a.minZ ∧ a.maxZ ≤ b.maxZ)

def matchesVerifiedEmpty (entry? : Option VerifiedEmptyEntry) (c : ShipCandidate) (q : Box3) : Bool :=
  match entry? with
  | none => false
  | some e =>
    e.shipId == c.id &&
    e.recordedVersion == c.plotVersion &&
    e.recordedLastPose == c.lastPose &&
    e.recordedLogicalPose == c.logicalPose &&
    q.subsetBool e.paddedBox

/-- Threshold identity lookup equivalence (`CollisionFrameStack.VerifiedEmptyFrame`, threshold `16`). -/
def lookupEmptyEntry (entries : List VerifiedEmptyEntry) (shipId : Nat) : Option VerifiedEmptyEntry :=
  if entries.length < 16 then
    entries.find? (fun e => e.shipId == shipId)
  else
    entries.find? (fun e => e.shipId == shipId)

theorem threshold_indexed_lookup_matches_linear
    (entries : List VerifiedEmptyEntry) (c : ShipCandidate) (q : Box3)
    (hUniqueIds : (entries.map VerifiedEmptyEntry.shipId).Nodup) :
    matchesVerifiedEmpty (lookupEmptyEntry entries c.id) c q =
      entries.any (fun e => matchesVerifiedEmpty (some e) c q) := by
  unfold lookupEmptyEntry
  have hEq : matchesVerifiedEmpty (entries.find? (fun e => e.shipId == c.id)) c q =
      entries.any (fun e => matchesVerifiedEmpty (some e) c q) := by
    induction entries with
    | nil => rfl
    | cons e es ih =>
      rw [List.map_cons, List.nodup_cons] at hUniqueIds
      obtain ⟨hNotInEs, hEsNd⟩ := hUniqueIds
      simp only [List.find?_cons, List.any_cons]
      by_cases hid : e.shipId = c.id
      · rw [beq_iff_eq.mpr hid]
        have hRestFalse : es.any (fun e' => matchesVerifiedEmpty (some e') c q) = false := by
          rw [List.any_eq_false]
          intro e' he'
          have hne : e'.shipId ≠ c.id := fun heq =>
            hNotInEs (by rw [hid, ← heq]; exact List.mem_map_of_mem he')
          simp [matchesVerifiedEmpty, beq_false_of_ne hne]
        rw [hRestFalse, Bool.or_false]
      · simp only [beq_false_of_ne hid]
        have hmFalse : matchesVerifiedEmpty (some e) c q = false := by
          simp [matchesVerifiedEmpty, beq_false_of_ne hid]
        rw [hmFalse, Bool.false_or]
        exact ih hEsNd
  by_cases hlt : entries.length < 16 <;> simpa [hlt] using hEq

structure SubstepState where
  motion : Float
  tracking : Option Nat
  stopTrackingAtEnd : Bool
  subLevelPose : Nat
  firstCollisions : List Nat
  deriving DecidableEq

def resolveCandidateStep
    (narrowResolve : SubstepState → Nat → List Pos3 → SubstepState)
    (st : SubstepState) (step : Nat) (c : ShipCandidate) (blocks : List Pos3) : SubstepState :=
  if c.isVehicle then st
  else
    -- Stock always updates `subLevelPose` before checking `enormousVolume` or iterating `blocks`!
    let stPose := { st with subLevelPose := c.lerpPose step }
    if c.enormousVolume then stPose
    else
      let nonAirBlocks := blocks.filter (fun p => !c.isAir p)
      let stTrack :=
        if stPose.tracking == some c.id && nonAirBlocks.isEmpty then
          { stPose with stopTrackingAtEnd := true }
        else stPose
      narrowResolve stTrack c.id nonAirBlocks

def runSubstepCandidates
    (narrowResolve : SubstepState → Nat → List Pos3 → SubstepState)
    (blockProvider : ShipCandidate → Box3 → List Pos3)
    (step : Nat) : SubstepState → List ShipCandidate → SubstepState
  | st, [] => st
  | st, c :: cs =>
    let q := c.substepQuery step
    let st' := resolveCandidateStep narrowResolve st step c (blockProvider c q)
    runSubstepCandidates narrowResolve blockProvider step st' cs

def runSubsteps
    (stepAdvance : SubstepState → Nat → SubstepState)
    (narrowResolve : SubstepState → Nat → List Pos3 → SubstepState)
    (blockProvider : ShipCandidate → Box3 → List Pos3)
    (candidates : List ShipCandidate) : Nat → Nat → SubstepState → SubstepState
  | 0, _, st => st
  | k + 1, curStep, st =>
    let stAdv := stepAdvance st curStep
    let stAfterShips := runSubstepCandidates narrowResolve blockProvider curStep stAdv candidates
    runSubsteps stepAdvance narrowResolve blockProvider candidates k (curStep + 1) stAfterShips

structure CollisionOutcome where
  motion : Float
  tracking : Option Nat
  subLevelPose : Nat
  firstCollisions : Option (List Nat)
  deriving DecidableEq

def finalizeOutcome (st : SubstepState) : CollisionOutcome :=
  { motion := st.motion
    tracking := if st.stopTrackingAtEnd then none else st.tracking
    subLevelPose := st.subLevelPose
    firstCollisions := some st.firstCollisions }

def stockCollide
    (directSumMotion : Float)
    (initPose : Nat)
    (initTracking : Option Nat)
    (substeps : Nat)
    (stepAdvance : SubstepState → Nat → SubstepState)
    (narrowResolve : SubstepState → Nat → List Pos3 → SubstepState)
    (candidates : List ShipCandidate) : CollisionOutcome :=
  if candidates.isEmpty then
    { motion := directSumMotion, tracking := initTracking, subLevelPose := initPose, firstCollisions := none }
  else
    let init : SubstepState := ⟨0.0, initTracking, false, initPose, []⟩
    finalizeOutcome (runSubsteps stepAdvance narrowResolve (fun _ q => stockBetweenClosed q) candidates substeps 1 init)

def optCollide
    (customOrientation : Bool)
    (directSumMotion : Float)
    (initPose : Nat)
    (initTracking : Option Nat)
    (substeps : Nat)
    (stepAdvance : SubstepState → Nat → SubstepState)
    (narrowResolve : SubstepState → Nat → List Pos3 → SubstepState)
    (candidates : List ShipCandidate) : CollisionOutcome :=
  if candidates.isEmpty then
    { motion := directSumMotion, tracking := initTracking, subLevelPose := initPose, firstCollisions := none }
  else
    let verified := candidates.filterMap (recordVerifiedEmpty customOrientation initTracking)
    let provider : ShipCandidate → Box3 → List Pos3 := fun c q =>
      if verified.any (fun e => matchesVerifiedEmpty (some e) c q) then []
      else sparseCollectNonAir c.isClientSide c.serverPlotBox q c.secEmpty c.isAir
    let init : SubstepState := ⟨0.0, initTracking, false, initPose, []⟩
    finalizeOutcome (runSubsteps stepAdvance narrowResolve provider candidates substeps 1 init)

-- Top-level behavioral equivalence: keeping empty candidates in `intersecting` while short-circuiting `betweenClosed`
-- preserves exact `motion` (`fma` rounding), `firstCollisions` (`none` vs `some []`), `tracking`, and `subLevelPose`!
theorem optCollide_eq_stockCollide
    (customOrientation : Bool)
    (directSumMotion : Float)
    (initPose : Nat)
    (initTracking : Option Nat)
    (substeps : Nat)
    (stepAdvance : SubstepState → Nat → SubstepState)
    (narrowResolve : SubstepState → Nat → List Pos3 → SubstepState)
    (candidates : List ShipCandidate)
    (hunique : ∀ a ∈ candidates, ∀ b ∈ candidates, a.id = b.id → a = b)
    (hwf : ∀ c ∈ candidates,
      (c.isClientSide = false → occupiedWithin c.isAir c.serverPlotBox) ∧
      (∀ p, c.secEmpty (p.x / 16) (p.y / 16) (p.z / 16) = true → c.isAir p = true)) :
    optCollide customOrientation directSumMotion initPose initTracking substeps stepAdvance narrowResolve candidates =
      stockCollide directSumMotion initPose initTracking substeps stepAdvance narrowResolve candidates := by
  unfold optCollide stockCollide
  cases hemptyCands : candidates.isEmpty with
  | true => rfl
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte]
    let verified := candidates.filterMap (recordVerifiedEmpty customOrientation initTracking)
    let provider : ShipCandidate → Box3 → List Pos3 := fun c q =>
      if verified.any (fun e => matchesVerifiedEmpty (some e) c q) then []
      else sparseCollectNonAir c.isClientSide c.serverPlotBox q c.secEmpty c.isAir
    have hprov : ∀ c ∈ candidates, ∀ q,
        (provider c q).filter (fun p => !c.isAir p) = (stockBetweenClosed q).filter (fun p => !c.isAir p) := by
      intro c hc q
      obtain ⟨hserv, hsec⟩ := hwf c hc
      dsimp only [provider]
      by_cases hhit : verified.any (fun e => matchesVerifiedEmpty (some e) c q) = true
      · simp only [hhit, ↓reduceIte, List.filter_nil]
        rw [List.any_eq_true] at hhit
        rcases hhit with ⟨e, heMem, hmatch⟩
        simp only [verified, List.mem_filterMap] at heMem
        rcases heMem with ⟨c0, hc0Mem, hrec⟩
        simp only [matchesVerifiedEmpty, Box3.subsetBool, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hmatch
        rcases hmatch with ⟨⟨⟨⟨hidEq, _⟩, _⟩, _⟩, hqSub⟩
        dsimp only [recordVerifiedEmpty] at hrec
        split at hrec
        · simp at hrec
        · split at hrec
          · rename_i hscanEmpty
            injection hrec with heEq
            subst heEq
            have hc0Eq : c0 = c := hunique c0 hc0Mem c hc hidEq
            subst hc0Eq
            have hnil := List.isEmpty_iff.mp hscanEmpty
            symm
            rw [List.filter_eq_nil_iff]
            intro p hp
            have hqp : q.contains p = true := (mem_stockBetweenClosed_iff q p).mp hp
            have hpadP : (padTrajectoryBox c0.trajBox).contains p = true := by
              dsimp only at hqSub
              dsimp only [Box3.contains] at hqp ⊢
              simp only [decide_eq_true_eq] at hqp ⊢
              omega
            have hair := empty_sparseCollect_implies_query_all_air
              c0.isClientSide c0.serverPlotBox (padTrajectoryBox c0.trajBox) c0.secEmpty c0.isAir hserv hsec hnil p hpadP
            simp [hair]
          · simp at hrec
      · simp only [Bool.not_eq_true] at hhit
        simp only [hhit, Bool.false_eq_true, ↓reduceIte]
        rw [sparseCollectNonAir_eq_stockBetweenClosed_nonAir c.isClientSide c.serverPlotBox q c.secEmpty c.isAir hserv hsec,
          List.filter_filter]
        simp
    have hcandLoop : ∀ (step : Nat) (st : SubstepState) (cs : List ShipCandidate),
        (∀ c ∈ cs, c ∈ candidates) →
        runSubstepCandidates narrowResolve provider step st cs =
          runSubstepCandidates narrowResolve (fun _ q => stockBetweenClosed q) step st cs := by
      intro step st cs hsub
      induction cs generalizing st with
      | nil => rfl
      | cons c rest ih =>
        have hcMem : c ∈ candidates := hsub c List.mem_cons_self
        have hstepEq : resolveCandidateStep narrowResolve st step c (provider c (c.substepQuery step)) =
            resolveCandidateStep narrowResolve st step c (stockBetweenClosed (c.substepQuery step)) := by
          unfold resolveCandidateStep
          rw [hprov c hcMem (c.substepQuery step)]
        simp only [runSubstepCandidates, hstepEq]
        exact ih _ (fun x hx => hsub x (List.mem_cons_of_mem c hx))
    have hsubLoop : ∀ (k curStep : Nat) (st : SubstepState),
        runSubsteps stepAdvance narrowResolve provider candidates k curStep st =
          runSubsteps stepAdvance narrowResolve (fun _ q => stockBetweenClosed q) candidates k curStep st := by
      intro k
      induction k with
      | zero => intro _ _; rfl
      | succ k ih =>
        intro curStep st
        simp only [runSubsteps, hcandLoop curStep (stepAdvance st curStep) candidates (fun _ h => h)]
        exact ih (curStep + 1) _
    congr 1
    exact hsubLoop substeps 1 _

end SableBetterTpsVerify.EntityCollisionPrune
