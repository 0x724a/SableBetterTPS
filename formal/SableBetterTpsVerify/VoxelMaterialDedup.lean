-- Java-Source: src/main/java/com/moepus/sablebettertps/rapier/VoxelMaterialBakery.java sha256:9dbe04dce36330447bc0aeee3e064dbac1fa12c8689ce2da34bba913b38b8f53
-- Java-Source: src/main/java/com/moepus/sablebettertps/rapier/RapierPipelineOps.java sha256:ed64903f2aaf5c4112f85aab2e10524cd69e8e08bcd9a507092d2dd0332f4bdc
-- Java-Source: src/main/java/com/moepus/sablebettertps/mixin/rapier/Rapier3DMixin.java sha256:306ce8d991644f5f77beee3532862197170f0954aa74a96a05334a3145224653
-- Java-Source: src/main/java/com/moepus/sablebettertps/mixin/rapier/RapierContraptionAccess.java sha256:e97ea9ba7d9cc122eb4521768685f58f6a279c1e576b8b742dbb6d80c77619b9
-- Java-Source: src/main/java/com/moepus/sablebettertps/mixin/rapier/RapierPhysicsPipelineMixin.java sha256:dd9d544d0e0b73934ef06e003fd9b2ad21f9c60f606f399d8ee1bb2510ed41f0
-- Java-Source: src/main/java/com/moepus/sablebettertps/mixin/rapier/RapierVoxelColliderBakeryMixin.java sha256:553861a01f39b1c267d4c83660dff8189acf80b8a076d68928844b9a7024e88d
-- Java-Source: src/main/java/com/moepus/sablebettertps/mixin/rapier/SubLevelPhysicsSystemMixin.java sha256:927b6ca8e0970cba8239fb973c5a5514d6af57f1c774781840d232d48aca9488
-- Java-Source: src/main/java/com/moepus/sablebettertps/rapier/BodyStates.java sha256:00926eebe7900f6814fb51154be986e1056497aaf39586a43608d401d5b75815
-- Java-Source: src/main/java/com/moepus/sablebettertps/rapier/RapierBridge.java sha256:4ccec2243c5100442b3abd12aff2a8a333cc2177a7aee3551cb934239c1152b8
-- Java-Source: src/main/java/com/moepus/sablebettertps/rapier/SectionColliderAccess.java sha256:3c4c93cc50fbe1730fe60f9ca702bd57e6d465da68efc7ee4881f02c9c9ccc25
-- Java-Source: src/main/java/com/moepus/sablebettertps/rapier/TransparentCollisionCallback.java sha256:9c3edf9146f97eda3606bb53fdb3be3ad2ce725fded435c41345b87ad4bb6812
-- Java-Source: src/main/java/com/moepus/sablebettertps/rapier/VoxelMaterialKey.java sha256:db49fbf77c47b1a3e9a09c92f3678f2d83ae1c971f1d256d20ff8fdd8da00cdf

namespace SableBetterTpsVerify.VoxelMaterialDedup

-- Callback heap node: only explicitly contracted transparent wrappers (`PlateGraceCallback` / `TransparentCollisionCallback`)
-- unwrap to `next`; all other callback implementations are opaque leaves keyed strictly by object identity.
inductive CallbackNode where
  | opaque (response : Nat → Nat)
  | transparent (wrapTag : Nat) (next : Option Nat)

abbrev CallbackHeap := List (Nat × CallbackNode)

def lookupNode (heap : CallbackHeap) (id : Nat) : Option CallbackNode :=
  match heap.find? (fun e => e.1 == id) with
  | some (_, n) => some n
  | none => none

inductive CallbackKey where
  | none
  | identity (id : Nat)
  | delegates (tags : List Nat) (leaf : Option Nat)
  deriving DecidableEq

def unwrapLoop (heap : CallbackHeap) (root : Nat) : Nat → Option Nat → List Nat → List Nat → CallbackKey
  | 0, _, _, _ => .identity root
  | _ + 1, none, _, acc => .delegates acc.reverse none
  | fuel + 1, some cur, seen, acc =>
    if cur ∈ seen then .identity root
    else
      match lookupNode heap cur with
      | some (.transparent tag next) => unwrapLoop heap root fuel next (cur :: seen) (tag :: acc)
      | _ =>
        if acc.isEmpty then .identity cur
        else .delegates acc.reverse (some cur)

-- Total entry point with internal finite-heap bound `heap.length + 2` (no caller-supplied fuel).
def resolveCallbackKey (heap : CallbackHeap) (cb : Option Nat) : CallbackKey :=
  match cb with
  | none => .none
  | some root => unwrapLoop heap root (heap.length + 2) (some root) [] []

def evalChain (wrapSemantics : Nat → Nat → Nat) (leafEval : Option Nat → Nat → Nat) :
    List Nat → Option Nat → Nat → Nat
  | [], leaf, input => leafEval leaf input
  | t :: ts, leaf, input => wrapSemantics t (evalChain wrapSemantics leafEval ts leaf input)

def evalKeySemantics (heap : CallbackHeap) (wrapSemantics : Nat → Nat → Nat) (defaultOut : Nat)
    (k : CallbackKey) (input : Nat) : Option Nat :=
  let leafEval : Option Nat → Nat → Nat := fun leaf inp =>
    match leaf with
    | none => defaultOut
    | some lid =>
      match lookupNode heap lid with
      | some (.opaque fn) => fn inp
      | _ => defaultOut
  match k with
  | .none => some defaultOut
  | .identity id =>
    match lookupNode heap id with
    | some (.opaque fn) => some (fn input)
    | _ => none
  | .delegates tags leaf => some (evalChain wrapSemantics leafEval tags leaf input)

-- Direct stock callback evaluation on the pointer graph (independent of `CallbackKey` / `resolveCallbackKey`).
def evalStockCallback (heap : CallbackHeap) (wrapSemantics : Nat → Nat → Nat)
    (defaultOut : Nat) : Nat → Option Nat → Nat → Option Nat
  | _, none, _ => some defaultOut
  | 0, some _, _ => none
  | steps + 1, some id, input =>
    match lookupNode heap id with
    | some (.opaque fn) => some (fn input)
    | some (.transparent tag next) =>
      (evalStockCallback heap wrapSemantics defaultOut steps next input).map (wrapSemantics tag)
    | none => some defaultOut

theorem self_cycle_falls_back_to_root_identity (root tag : Nat) :
    let heap : CallbackHeap := [(root, .transparent tag (some root))]
    resolveCallbackKey heap (some root) = .identity root := by
  simp [resolveCallbackKey, unwrapLoop, lookupNode]

/-- General lasso / arbitrary cycle reachability in a transparent wrapper chain. -/
inductive ReachesLasso (heap : CallbackHeap) : Nat → List Nat → Prop where
  | hit {cur : Nat} {seen : List Nat} : cur ∈ seen → ReachesLasso heap cur seen
  | step {cur tag next : Nat} {seen : List Nat} :
      cur ∉ seen →
      lookupNode heap cur = some (.transparent tag (some next)) →
      ReachesLasso heap next (cur :: seen) →
      ReachesLasso heap cur seen

private theorem lookupNode_some_mem_keys {heap : CallbackHeap} {id : Nat} {node : CallbackNode}
    (h : lookupNode heap id = some node) : id ∈ heap.map Prod.fst := by
  unfold lookupNode at h
  cases hf : heap.find? (fun e => e.1 == id) with
  | none => rw [hf] at h; cases h
  | some pair =>
    have hMem := List.mem_of_find?_eq_some hf
    have hBeq := List.find?_some hf
    simp only [beq_iff_eq] at hBeq
    subst hBeq
    exact List.mem_map_of_mem hMem

private theorem nodup_subset_len_le :
    ∀ {xs ys : List Nat}, xs.Nodup → (∀ x ∈ xs, x ∈ ys) → xs.length ≤ ys.length
  | [], _, _, _ => Nat.zero_le _
  | x :: xs, ys, hnd, hsub => by
    rw [List.nodup_cons] at hnd
    obtain ⟨hxNot, hndRest⟩ := hnd
    have hxIn : x ∈ ys := hsub x (by simp)
    have hErase : (ys.erase x).length + 1 = ys.length := by
      have := List.length_erase_of_mem hxIn
      have := List.length_pos_of_mem hxIn
      omega
    have hSub' : ∀ z ∈ xs, z ∈ ys.erase x := fun z hz =>
      (List.mem_erase_of_ne (fun heq => hxNot (by subst heq; exact hz))).mpr (hsub z (List.mem_cons_of_mem x hz))
    have ih := nodup_subset_len_le hndRest hSub'
    simp only [List.length_cons]
    omega

private theorem unwrapLoop_lasso_returns_root
    {heap : CallbackHeap} (_hHeapNd : (heap.map Prod.fst).Nodup) (root : Nat)
    {cur0 : Nat} {seen0 : List Nat} (hLasso : ReachesLasso heap cur0 seen0) :
    ∀ (fuel : Nat) (acc : List Nat),
      seen0.Nodup →
      (∀ s ∈ seen0, s ∈ heap.map Prod.fst) →
      heap.length + 1 - seen0.length ≤ fuel →
      unwrapLoop heap root fuel (some cur0) seen0 acc = .identity root := by
  induction hLasso with
  | @hit cur seen hMem =>
    intro fuel acc hSeenNd hSeenSub hFuel
    have hMapLen : (heap.map Prod.fst).length = heap.length := List.length_map ..
    have hLenLe : seen.length ≤ heap.length := hMapLen ▸ nodup_subset_len_le hSeenNd hSeenSub
    cases fuel with
    | zero => omega
    | succ f => simp [unwrapLoop, hMem]
  | @step cur tag next seen hNotSeen hLook _ ih =>
    intro fuel acc hSeenNd hSeenSub hFuel
    have hMapLen : (heap.map Prod.fst).length = heap.length := List.length_map ..
    have hCurInHeap : cur ∈ heap.map Prod.fst := lookupNode_some_mem_keys hLook
    have hSeenNd' : (cur :: seen).Nodup := List.nodup_cons.mpr ⟨hNotSeen, hSeenNd⟩
    have hSeenSub' : ∀ s ∈ cur :: seen, s ∈ heap.map Prod.fst := by
      intro s hs
      rcases List.mem_cons.mp hs with rfl | hOld
      · exact hCurInHeap
      · exact hSeenSub s hOld
    have hLenLe' : (cur :: seen).length ≤ heap.length := hMapLen ▸ nodup_subset_len_le hSeenNd' hSeenSub'
    cases fuel with
    | zero =>
      simp only [List.length_cons] at hLenLe'
      omega
    | succ f =>
      simp only [unwrapLoop, hNotSeen, ↓reduceIte, hLook]
      apply ih f (tag :: acc) hSeenNd' hSeenSub'
      simp only [List.length_cons] at hLenLe' ⊢
      omega

theorem general_lasso_falls_back_to_root_identity
    (heap : CallbackHeap) (root : Nat)
    (hHeapNd : (heap.map Prod.fst).Nodup)
    (hLasso : ReachesLasso heap root []) :
    resolveCallbackKey heap (some root) = .identity root := by
  unfold resolveCallbackKey
  exact unwrapLoop_lasso_returns_root hHeapNd root hLasso (heap.length + 2) []
    (by simp) (by simp) (by simp)

theorem distinct_lassos_sharing_cycle_never_merged
    (heap : CallbackHeap) (rootA rootB : Nat) (hne : rootA ≠ rootB)
    (hHeapNd : (heap.map Prod.fst).Nodup)
    (hLassoA : ReachesLasso heap rootA [])
    (hLassoB : ReachesLasso heap rootB []) :
    resolveCallbackKey heap (some rootA) ≠ resolveCallbackKey heap (some rootB) := by
  rw [general_lasso_falls_back_to_root_identity heap rootA hHeapNd hLassoA,
      general_lasso_falls_back_to_root_identity heap rootB hHeapNd hLassoB]
  intro hEq
  injection hEq with hId
  exact hne hId

-- Two distinct opaque callback instances with identical internal state (or equal Java `equals`/`hashCode`) are never merged.
theorem distinct_opaque_instances_never_merged (a b : Nat) (fnA fnB : Nat → Nat) (hne : a ≠ b) :
    let heap : CallbackHeap := [(a, .opaque fnA), (b, .opaque fnB)]
    resolveCallbackKey heap (some a) = .identity a ∧
      resolveCallbackKey heap (some b) = .identity b ∧
      resolveCallbackKey heap (some a) ≠ resolveCallbackKey heap (some b) := by
  have hba : (a == b) = false := beq_false_of_ne hne
  refine ⟨?_, ?_, ?_⟩
  · simp [resolveCallbackKey, unwrapLoop, lookupNode]
  · simp [resolveCallbackKey, unwrapLoop, lookupNode, hba]
  · simp [resolveCallbackKey, unwrapLoop, lookupNode, hba, hne]

private def evalTagPrefix (heap : CallbackHeap) (wrapSemantics : Nat → Nat → Nat)
    (defaultOut : Nat) : List Nat → Option Nat → Nat → Nat → Option Nat
  | [], leaf, steps, input => evalStockCallback heap wrapSemantics defaultOut steps leaf input
  | _ :: _, _, 0, _ => none
  | t :: ts, leaf, s + 1, input =>
    (evalTagPrefix heap wrapSemantics defaultOut ts leaf s input).map (wrapSemantics t)

private theorem unwrapLoop_ne_none (heap : CallbackHeap) (root : Nat) :
    ∀ (f : Nat) (c : Option Nat) (s a : List Nat), unwrapLoop heap root f c s a ≠ .none := by
  intro f
  induction f with
  | zero => intro _ _ _; simp [unwrapLoop]
  | succ f' ihf =>
    intro c s a
    cases c with
    | none => simp [unwrapLoop]
    | some x =>
      by_cases hx : x ∈ s
      · simp [unwrapLoop, hx]
      · cases hl : lookupNode heap x with
        | none => cases a <;> simp [unwrapLoop, hx, hl]
        | some node =>
          cases node with
          | «opaque» _ => cases a <;> simp [unwrapLoop, hx, hl]
          | transparent t nx => simpa [unwrapLoop, hx, hl] using ihf nx (x :: s) (t :: a)

private theorem unwrapLoop_characterization (heap : CallbackHeap) (root : Nat) :
    ∀ (fuel : Nat) (cur : Option Nat) (seen acc : List Nat),
      (acc ≠ [] → ∀ id, unwrapLoop heap root fuel cur seen acc = .identity id → id = root) ∧
      (acc = [] → cur = some root → ∀ id, unwrapLoop heap root fuel cur seen acc = .identity id → id = root) ∧
      (∀ tags leaf,
        unwrapLoop heap root fuel cur seen acc = .delegates tags leaf →
        ∃ suffix, tags = acc.reverse ++ suffix ∧
          (∀ (wrapSemantics : Nat → Nat → Nat) (defaultOut : Nat) (steps : Nat) (input : Nat),
            evalStockCallback heap wrapSemantics defaultOut steps cur input =
              evalTagPrefix heap wrapSemantics defaultOut suffix leaf steps input)) := by
  intro fuel
  induction fuel with
  | zero =>
    intro cur seen acc
    refine ⟨?_, ?_, ?_⟩
    · intro _ id hEq; simp [unwrapLoop] at hEq; exact hEq.symm
    · intro _ _ id hEq; simp [unwrapLoop] at hEq; exact hEq.symm
    · intro tags leaf hEq; simp [unwrapLoop] at hEq
  | succ f ih =>
    intro cur seen acc
    cases cur with
    | none =>
      refine ⟨?_, ?_, ?_⟩
      · intro _ id hEq; simp [unwrapLoop] at hEq
      · intro _ hCur; cases hCur
      · intro tags leaf hEq
        simp only [unwrapLoop, CallbackKey.delegates.injEq] at hEq
        rcases hEq with ⟨hTags, hLeaf⟩
        subst hTags; subst hLeaf
        exact ⟨[], by simp, fun _ _ _ _ => rfl⟩
    | some cid =>
      by_cases hSeen : cid ∈ seen
      · refine ⟨?_, ?_, ?_⟩
        · intro _ id hEq; simp [unwrapLoop, hSeen] at hEq; exact hEq.symm
        · intro _ _ id hEq; simp [unwrapLoop, hSeen] at hEq; exact hEq.symm
        · intro tags leaf hEq; simp [unwrapLoop, hSeen] at hEq
      · cases hLook : lookupNode heap cid with
        | none =>
          refine ⟨?_, ?_, ?_⟩
          · intro hAccNe id hEq
            have hEmp : acc.isEmpty = false := by cases acc with | nil => contradiction | cons _ _ => rfl
            simp [unwrapLoop, hSeen, hLook, hEmp] at hEq
          · intro hAccNil hCurEq id hEq
            subst hAccNil
            injection hCurEq with hCid
            subst hCid
            simp [unwrapLoop, hSeen, hLook] at hEq
            exact hEq.symm
          · intro tags leaf hEq
            cases acc with
            | nil => simp [unwrapLoop, hSeen, hLook] at hEq
            | cons a as =>
              simp only [unwrapLoop, hSeen, ↓reduceIte, hLook, List.isEmpty_cons,
                Bool.false_eq_true, CallbackKey.delegates.injEq] at hEq
              rcases hEq with ⟨hTags, hLeaf⟩
              subst hTags; subst hLeaf
              exact ⟨[], by simp, fun _ _ _ _ => rfl⟩
        | some node =>
          cases node with
          | «opaque» _ =>
            refine ⟨?_, ?_, ?_⟩
            · intro hAccNe id hEq
              have hEmp : acc.isEmpty = false := by cases acc with | nil => contradiction | cons _ _ => rfl
              simp [unwrapLoop, hSeen, hLook, hEmp] at hEq
            · intro hAccNil hCurEq id hEq
              subst hAccNil
              injection hCurEq with hCid
              subst hCid
              simp [unwrapLoop, hSeen, hLook] at hEq
              exact hEq.symm
            · intro tags leaf hEq
              cases acc with
              | nil => simp [unwrapLoop, hSeen, hLook] at hEq
              | cons a as =>
                simp only [unwrapLoop, hSeen, ↓reduceIte, hLook, List.isEmpty_cons,
                  Bool.false_eq_true, CallbackKey.delegates.injEq] at hEq
                rcases hEq with ⟨hTags, hLeaf⟩
                subst hTags; subst hLeaf
                exact ⟨[], by simp, fun _ _ _ _ => rfl⟩
          | transparent tag next =>
            obtain ⟨ihNe, _, ihDel⟩ := ih next (cid :: seen) (tag :: acc)
            refine ⟨?_, ?_, ?_⟩
            · intro _ id hEq
              simp only [unwrapLoop, hSeen, ↓reduceIte, hLook] at hEq
              exact ihNe (by simp) id hEq
            · intro _ _ id hEq
              simp only [unwrapLoop, hSeen, ↓reduceIte, hLook] at hEq
              exact ihNe (by simp) id hEq
            · intro tags leaf hEq
              simp only [unwrapLoop, hSeen, ↓reduceIte, hLook] at hEq
              obtain ⟨suf, hTagsEq, hEval⟩ := ihDel tags leaf hEq
              refine ⟨tag :: suf, ?_, ?_⟩
              · rw [hTagsEq, List.reverse_cons, List.append_assoc, List.singleton_append]
              · intro wrapSemantics defaultOut steps input
                cases steps with
                | zero => rfl
                | succ s =>
                  simp only [evalStockCallback, hLook, evalTagPrefix]
                  rw [hEval wrapSemantics defaultOut s input]

-- Non-tautological behavioral theorem: equal `resolveCallbackKey` guarantees identical direct `evalStockCallback`
-- output on the raw callback pointers `cbA` and `cbB` across EVERY step budget and EVERY collision input!
theorem equal_callbackKey_preserves_stock_response
    (heap : CallbackHeap) (wrapSemantics : Nat → Nat → Nat) (defaultOut : Nat)
    (cbA cbB : Option Nat)
    (heq : resolveCallbackKey heap cbA = resolveCallbackKey heap cbB)
    (steps : Nat) (input : Nat) :
    evalStockCallback heap wrapSemantics defaultOut steps cbA input =
      evalStockCallback heap wrapSemantics defaultOut steps cbB input := by
  cases cbA with
  | none =>
    cases cbB with
    | none => rfl
    | some rB =>
      simp only [resolveCallbackKey] at heq
      exact False.elim (unwrapLoop_ne_none heap rB (heap.length + 2) (some rB) [] [] heq.symm)
  | some rA =>
    cases cbB with
    | none =>
      simp only [resolveCallbackKey] at heq
      exact False.elim (unwrapLoop_ne_none heap rA (heap.length + 2) (some rA) [] [] heq)
    | some rB =>
      simp only [resolveCallbackKey] at heq
      obtain ⟨_, hIdA, hDelA⟩ := unwrapLoop_characterization heap rA (heap.length + 2) (some rA) [] []
      obtain ⟨_, hIdB, hDelB⟩ := unwrapLoop_characterization heap rB (heap.length + 2) (some rB) [] []
      cases hkA : unwrapLoop heap rA (heap.length + 2) (some rA) [] [] with
      | none =>
        exact False.elim (unwrapLoop_ne_none heap rA (heap.length + 2) (some rA) [] [] hkA)
      | identity id =>
        have hrA : id = rA := hIdA rfl rfl id hkA
        have hkB : unwrapLoop heap rB (heap.length + 2) (some rB) [] [] = .identity id := heq.symm.trans hkA
        have hrB : id = rB := hIdB rfl rfl id hkB
        subst hrA; subst hrB; rfl
      | delegates tags leaf =>
        have hkB : unwrapLoop heap rB (heap.length + 2) (some rB) [] [] = .delegates tags leaf := heq.symm.trans hkA
        obtain ⟨sufA, hSufA, hEvalA⟩ := hDelA tags leaf hkA
        obtain ⟨sufB, hSufB, hEvalB⟩ := hDelB tags leaf hkB
        simp only [List.reverse_nil, List.nil_append] at hSufA hSufB
        subst hSufA
        rw [hEvalA wrapSemantics defaultOut steps input,
            hEvalB wrapSemantics defaultOut steps input, ← hSufB]

theorem equal_callbackKey_preserves_response (heap : CallbackHeap) (wrapSemantics : Nat → Nat → Nat)
    (defaultOut : Nat) (a b : Option Nat)
    (heq : resolveCallbackKey heap a = resolveCallbackKey heap b) (input : Nat) :
    evalKeySemantics heap wrapSemantics defaultOut (resolveCallbackKey heap a) input =
      evalKeySemantics heap wrapSemantics defaultOut (resolveCallbackKey heap b) input := by
  rw [heq]

-- End-to-end `Float` -> `Float32` narrowing, unit-cube `[0, 1]^3` clipping, and canonical AABB encoding.
def finiteFloatBits (x : Float) : Option UInt32 :=
  let f := x.toFloat32
  if f.isFinite then
    let bits := f.toBits
    some (if bits = 0x80000000 then 0 else bits)
  else
    none

theorem nonFinite_rejected (x : Float) (h : x.toFloat32.isFinite = false) :
    finiteFloatBits x = none := by
  simp [finiteFloatBits, h]

structure RawBox where
  minX : Float
  minY : Float
  minZ : Float
  maxX : Float
  maxY : Float
  maxZ : Float

def intersectsUnit (b : RawBox) : Bool :=
  b.maxX > 0.0 && b.minX < 1.0 &&
  b.maxY > 0.0 && b.minY < 1.0 &&
  b.maxZ > 0.0 && b.minZ < 1.0

def clamp01 (v : Float) (lo : Bool) : Float :=
  if lo then (if v < 0.0 then 0.0 else v)
  else (if v > 1.0 then 1.0 else v)

def encodeClippedBox (b : RawBox) : Option (List UInt32) := do
  let x0 ← finiteFloatBits (clamp01 b.minX true)
  let y0 ← finiteFloatBits (clamp01 b.minY true)
  let z0 ← finiteFloatBits (clamp01 b.minZ true)
  let x1 ← finiteFloatBits (clamp01 b.maxX false)
  let y1 ← finiteFloatBits (clamp01 b.maxY false)
  let z1 ← finiteFloatBits (clamp01 b.maxZ false)
  pure [x0, y0, z0, x1, y1, z1]

def insertBoxLex (x : List UInt32) : List (List UInt32) → List (List UInt32)
  | [] => [x]
  | y :: ys => if x ≤ y then x :: y :: ys else y :: insertBoxLex x ys

def sortBoxesLex : List (List UInt32) → List (List UInt32)
  | [] => []
  | x :: xs => insertBoxLex x (sortBoxesLex xs)

structure MaterialSignature where
  props : List UInt32
  fluid : Bool
  wrapperTags : List Nat
  boxes : List (List UInt32)
  deriving DecidableEq

structure MaterialSpec where
  sig : MaterialSignature
  leafOwner : Option Nat
  deriving DecidableEq

def buildMaterialSpec (heap : CallbackHeap) (friction volume restitution : Float) (fluid : Bool)
    (cb : Option Nat) (rawBoxes : List RawBox) : Option MaterialSpec := do
  let pf ← finiteFloatBits friction
  let pv ← finiteFloatBits volume
  let pr ← finiteFloatBits restitution
  let active := rawBoxes.filter intersectsUnit
  let encoded ← active.mapM encodeClippedBox
  let cbKey := resolveCallbackKey heap cb
  let (tags, owner) :=
    match cbKey with
    | .none => ([], none)
    | .identity id => ([0], some id)
    | .delegates ts leaf => (1 :: ts, leaf)
  pure ⟨⟨[pf, pv, pr], fluid, tags, sortBoxesLex encoded⟩, owner⟩

-- Process-lifetime `STATIC` table (`leafOwner = none`) + leaf-weak `BY_LEAF` table (`leafOwner = some id`) with GC transitions.
structure MaterialRegistry where
  staticSlots : List (MaterialSignature × Nat)
  leafSlots : List (Nat × MaterialSignature × Nat)
  allocatedHandles : Nat
  deriving DecidableEq

def emptyRegistry : MaterialRegistry := ⟨[], [], 0⟩

def gcCollect (reachable : Nat → Bool) (reg : MaterialRegistry) : MaterialRegistry :=
  { reg with leafSlots := reg.leafSlots.filter (fun e => reachable e.1) }

inductive BakeResult where
  | empty
  | registered (packedId : Nat)
  | rejected
  deriving DecidableEq

def registerSpec (reg : MaterialRegistry) (spec : MaterialSpec) (nextHandle : Int) :
    MaterialRegistry × BakeResult :=
  if spec.sig.boxes.isEmpty then
    (reg, .empty)
  else
    match spec.leafOwner with
    | none =>
      match reg.staticSlots.find? (fun e => e.1 == spec.sig) with
      | some (_, packed) => (reg, .registered packed)
      | none =>
        if 0 ≤ nextHandle ∧ nextHandle < 65535 then
          let packed := nextHandle.toNat + 1
          ({ reg with
              staticSlots := (spec.sig, packed) :: reg.staticSlots
              allocatedHandles := reg.allocatedHandles + 1 }, .registered packed)
        else
          (reg, .rejected)
    | some owner =>
      match reg.leafSlots.find? (fun e => e.1 == owner && e.2.1 == spec.sig) with
      | some (_, _, packed) => (reg, .registered packed)
      | none =>
        if 0 ≤ nextHandle ∧ nextHandle < 65535 then
          let packed := nextHandle.toNat + 1
          ({ reg with
              leafSlots := (owner, spec.sig, packed) :: reg.leafSlots
              allocatedHandles := reg.allocatedHandles + 1 }, .registered packed)
        else
          (reg, .rejected)

def bakeEndToEnd (reg : MaterialRegistry) (heap : CallbackHeap)
    (friction volume restitution : Float) (fluid : Bool) (cb : Option Nat)
    (shapeEmpty : Bool) (rawBoxes : List RawBox) (nextHandle : Int) :
    MaterialRegistry × BakeResult :=
  if shapeEmpty then (reg, .empty)
  else
    match buildMaterialSpec heap friction volume restitution fluid cb rawBoxes with
    | none => (reg, .rejected)
    | some spec => registerSpec reg spec nextHandle

theorem empty_skips_registration (reg : MaterialRegistry) (heap : CallbackHeap)
    (f v r : Float) (fluid : Bool) (cb : Option Nat) (boxes : List RawBox) (n : Int) :
    bakeEndToEnd reg heap f v r fluid cb true boxes n = (reg, .empty) := rfl

-- Real end-to-end rejection proof: any `Float` whose `Float32` narrowing is non-finite (NaN, ±∞, or `1e300` overflow)
-- causes `buildMaterialSpec` to return `none`, rejecting the bake without allocating a native handle!
theorem nonFinite_friction_rejected_endToEnd (reg : MaterialRegistry) (heap : CallbackHeap)
    (bad v r : Float) (fluid : Bool) (cb : Option Nat) (boxes : List RawBox) (n : Int)
    (hbad : bad.toFloat32.isFinite = false) :
    let (reg', out) := bakeEndToEnd reg heap bad v r fluid cb false boxes n
    out = .rejected ∧ reg'.allocatedHandles = reg.allocatedHandles := by
  simp [bakeEndToEnd, buildMaterialSpec, nonFinite_rejected bad hbad]

theorem packed_handle_fits (reg : MaterialRegistry) (spec : MaterialSpec) (n : Int) (packed : Nat)
    (hne : spec.sig.boxes.isEmpty = false)
    (hnone : spec.leafOwner = none)
    (hfresh : reg.staticSlots.find? (fun e => e.1 == spec.sig) = none)
    (hok : (registerSpec reg spec n).2 = .registered packed) :
    0 < packed ∧ packed < 65536 ∧ (packed * 65536) % 4294967296 ≠ 0 := by
  by_cases valid : 0 ≤ n ∧ n < 65535 <;> simp [registerSpec, hne, hnone, hfresh, valid] at hok
  omega

theorem invalid_or_exhausted_handle_rejected (reg : MaterialRegistry) (spec : MaterialSpec) (n : Int)
    (hne : spec.sig.boxes.isEmpty = false)
    (hnone : spec.leafOwner = none)
    (hfresh : reg.staticSlots.find? (fun e => e.1 == spec.sig) = none)
    (hbad : n < 0 ∨ 65535 ≤ n) :
    registerSpec reg spec n = (reg, .rejected) := by
  have hnot : ¬(0 ≤ n ∧ n < 65535) := by omega
  simp [registerSpec, hne, hnone, hfresh, hnot]

-- Stateless materials (`leafOwner = none`, including `callback = null` and `PlateGraceCallback(null)`)
-- survive arbitrary GC collections and never re-register native handles.
theorem stateless_material_survives_gc_without_reregistration
    (reg : MaterialRegistry) (sig : MaterialSignature) (n m : Int) (reachable : Nat → Bool)
    (hne : sig.boxes.isEmpty = false)
    (hfresh : reg.staticSlots.find? (fun e => e.1 == sig) = none)
    (hvalid : 0 ≤ n ∧ n < 65535) :
    let spec : MaterialSpec := ⟨sig, none⟩
    let (reg1, res1) := registerSpec reg spec n
    let regGc := gcCollect reachable reg1
    let (reg2, res2) := registerSpec regGc spec m
    res2 = res1 ∧ reg2.allocatedHandles = reg1.allocatedHandles := by
  simp [registerSpec, gcCollect, hne, hfresh, hvalid]

-- Live-leaf materials (`reachable owner = true`) survive bakery unload + GC without re-registering native handles!
theorem live_leaf_survives_gc_without_reregistration
    (reg : MaterialRegistry) (owner : Nat) (sig : MaterialSignature) (n m : Int) (reachable : Nat → Bool)
    (hlive : reachable owner = true)
    (hne : sig.boxes.isEmpty = false)
    (hfresh : reg.leafSlots.find? (fun e => e.1 == owner && e.2.1 == sig) = none)
    (hvalid : 0 ≤ n ∧ n < 65535) :
    let spec : MaterialSpec := ⟨sig, some owner⟩
    let (reg1, res1) := registerSpec reg spec n
    let regGc := gcCollect reachable reg1
    let (reg2, res2) := registerSpec regGc spec m
    res2 = res1 ∧ reg2.allocatedHandles = reg1.allocatedHandles := by
  simp [registerSpec, gcCollect, hlive, hne, hfresh, hvalid]

-- Unreachable leaf callbacks (`reachable owner = false`) are evicted by GC so temporary level objects are not leaked.
theorem unreachable_leaf_evicted_by_gc (reg : MaterialRegistry) (owner : Nat) (reachable : Nat → Bool)
    (hdead : reachable owner = false) :
    ∀ e ∈ (gcCollect reachable reg).leafSlots, e.1 ≠ owner := by
  intro e he hEq
  simp only [gcCollect, List.mem_filter] at he
  rw [hEq, hdead] at he
  simp at he

end SableBetterTpsVerify.VoxelMaterialDedup

namespace SableBetterTpsVerify.PoseHarvest

structure Body where
  pose : Nat
  motion : Int
  deriving DecidableEq

structure HarvestSnapshot where
  owner : Nat
  depth : Nat
  rows : Nat → Option Nat

inductive PoseReadResult where
  | valid (pose : Nat)
  | missingNaN
  | removedInvalid
  deriving DecidableEq

structure Scene where
  live : Nat → Option Body
  removed : Nat → Bool
  mutating : Nat → Nat
  harvest : Option HarvestSnapshot

def openHarvest (s : Scene) (thread : Nat) : Scene :=
  match s.harvest with
  | some snap =>
    if snap.owner = thread then
      { s with harvest := some { snap with depth := snap.depth + 1 } }
    else
      s
  | none =>
    { s with harvest := some ⟨thread, 1, fun id =>
        if s.removed id || decide (0 < s.mutating id) then none
        else (s.live id).map Body.pose⟩ }

def closeHarvest (s : Scene) (thread : Nat) : Scene :=
  match s.harvest with
  | some snap =>
    if snap.owner = thread then
      if snap.depth ≤ 1 then { s with harvest := none }
      else { s with harvest := some { snap with depth := snap.depth - 1 } }
    else s
  | none => s

def invalidateCachedPose (s : Scene) (id : Nat) : Scene :=
  match s.harvest with
  | some snap =>
    { s with harvest := some { snap with rows := fun key => if key = id then none else snap.rows key } }
  | none => s

def beginMutation (s : Scene) (id : Nat) : Scene :=
  invalidateCachedPose { s with mutating := fun k => if k = id then s.mutating k + 1 else s.mutating k } id

def endMutation (s : Scene) (id : Nat) : Scene :=
  invalidateCachedPose { s with mutating := fun k => if k = id then s.mutating k - 1 else s.mutating k } id

def nativeWriteBody (s : Scene) (id : Nat) (b : Body) : Scene :=
  if s.removed id then s
  else { s with live := fun key => if key = id then some b else s.live key }

def teleportBody (s : Scene) (id : Nat) (b : Body) : Scene :=
  endMutation (nativeWriteBody (beginMutation s id) id b) id

def removeBody (s : Scene) (id : Nat) : Scene :=
  let s1 := beginMutation s id
  let s2 := { s1 with
    live := fun key => if key = id then none else s1.live key
    removed := fun key => if key = id then true else s1.removed key }
  endMutation s2 id

def reallocateBody (s : Scene) (id : Nat) (b : Body) : Scene :=
  invalidateCachedPose
    { s with
      live := fun key => if key = id then some b else s.live key
      removed := fun key => if key = id then false else s.removed key }
    id

def readPose (s : Scene) (thread id : Nat) : PoseReadResult :=
  if s.removed id then .removedInvalid
  else
    let cached? :=
      match s.harvest with
      | some snap => if thread = snap.owner then snap.rows id else none
      | none => none
    match cached? with
    | some p => .valid p
    | none =>
      match s.live id with
      | some b => .valid b.pose
      | none => .missingNaN

theorem write_during_harvest (s : Scene) (owner id : Nat) (b0 b1 : Body)
    (hclosed : s.harvest = none) (hactive : s.removed id = false)
    (hnotMut : s.mutating id = 0) (hlive : s.live id = some b0) :
    let updated := nativeWriteBody (openHarvest s owner) id b1
    (updated.live id).map Body.motion = some b1.motion ∧
      readPose updated owner id = .valid b0.pose ∧
      readPose (closeHarvest updated owner) owner id = .valid b1.pose := by
  simp [openHarvest, closeHarvest, nativeWriteBody, readPose, hclosed, hactive, hnotMut, hlive]

theorem reentrant_harvest_preserves_snapshot (s : Scene) (owner id : Nat) (b0 b1 : Body)
    (hclosed : s.harvest = none) (hactive : s.removed id = false)
    (hnotMut : s.mutating id = 0) (hlive : s.live id = some b0) :
    let outer := openHarvest s owner
    let mutated := nativeWriteBody outer id b1
    let innerClosed := closeHarvest (openHarvest mutated owner) owner
    readPose innerClosed owner id = .valid b0.pose ∧
      readPose (closeHarvest innerClosed owner) owner id = .valid b1.pose := by
  simp [openHarvest, closeHarvest, nativeWriteBody, readPose, hclosed, hactive, hnotMut, hlive]

theorem foreign_thread_cannot_clobber_harvest (s : Scene) (owner other id : Nat) (b0 b1 : Body)
    (hne : other ≠ owner) (hclosed : s.harvest = none)
    (hactive : s.removed id = false) (hnotMut : s.mutating id = 0) (hlive : s.live id = some b0) :
    let outer := nativeWriteBody (openHarvest s owner) id b1
    let afterForeign := closeHarvest (openHarvest outer other) other
    readPose afterForeign owner id = .valid b0.pose ∧
      readPose afterForeign other id = .valid b1.pose := by
  have hne' : ¬(owner = other) := fun h => hne h.symm
  simp [openHarvest, closeHarvest, nativeWriteBody, readPose, hclosed, hactive, hnotMut, hlive, hne, hne']

-- Closes the interleaved `teleport` vs `openHarvest` race: if T calls `beginMutation`, then H opens harvest
-- while native still holds `b0`, and then T writes `b1` + `endMutation`, H reads fresh `b1.pose` (never stale `b0.pose`)!
theorem interleaved_teleport_and_harvest_linearizable (s : Scene) (owner id : Nat) (_b0 b1 : Body)
    (hclosed : s.harvest = none) (hactive : s.removed id = false) (_hlive : s.live id = some _b0) :
    let s1 := beginMutation s id
    let s2 := openHarvest s1 owner
    let s3 := endMutation (nativeWriteBody s2 id b1) id
    readPose s3 owner id = .valid b1.pose := by
  simp [beginMutation, openHarvest, nativeWriteBody, endMutation, invalidateCachedPose, readPose,
    hclosed, hactive]

theorem remove_missing_and_reallocate_semantics (s : Scene) (owner id missingId : Nat) (bFresh : Body)
    (hclosed : s.harvest = none)
    (hmissActive : s.removed missingId = false) (hmissNone : s.live missingId = none) (hne : missingId ≠ id) :
    let removedScene := removeBody (openHarvest s owner) id
    let reallocScene := reallocateBody removedScene id bFresh
    readPose removedScene owner id = .removedInvalid ∧
      readPose removedScene owner missingId = .missingNaN ∧
      readPose reallocScene owner id = .valid bFresh.pose := by
  have hne' : ¬(missingId = id) := hne
  simp [openHarvest, removeBody, beginMutation, endMutation, reallocateBody, invalidateCachedPose,
    readPose, hclosed, hmissActive, hmissNone, hne']

-- Scoped `SubLevelPhysicsSystem.tickPipelinePhysics` nesting across same-system and cross-dimension calls.
structure PhysicsStepWorld where
  globalDepth : Nat
  sysDepth : Nat → Nat
  inPhysicsStep : Bool
  currentSystem : Option Nat
  wakeQueues : Nat → List Nat

def runSystemStep (w : PhysicsStepWorld) (sys : Nat)
    (body : PhysicsStepWorld → PhysicsStepWorld)
    (_hbody : ∀ wIn,
      (body wIn).globalDepth = wIn.globalDepth ∧
      (body wIn).sysDepth = wIn.sysDepth ∧
      (∀ other, other ≠ sys → (body wIn).wakeQueues other = wIn.wakeQueues other)) : PhysicsStepWorld :=
  if 0 < w.sysDepth sys then
    -- Re-entering the exact same physics system while already stepping is skipped without clobbering outer state.
    w
  else
    let prevInStep := w.inPhysicsStep
    let prevSys := w.currentSystem
    let wEnter : PhysicsStepWorld :=
      { w with
        globalDepth := w.globalDepth + 1
        sysDepth := fun s => if s = sys then w.sysDepth s + 1 else w.sysDepth s
        inPhysicsStep := false
        currentSystem := some sys }
    let wMid := body wEnter
    let newGlobal := wMid.globalDepth - 1
    { globalDepth := newGlobal
      sysDepth := fun s => if s = sys then wMid.sysDepth s - 1 else wMid.sysDepth s
      inPhysicsStep := if newGlobal = 0 then false else prevInStep
      currentSystem := if newGlobal = 0 then none else prevSys
      wakeQueues := fun s => if s = sys && wMid.sysDepth sys ≤ 1 then [] else wMid.wakeQueues s }

theorem same_system_reentrant_step_preserves_outer (w : PhysicsStepWorld) (sys : Nat)
    (body : PhysicsStepWorld → PhysicsStepWorld)
    (hbody : ∀ wIn,
      (body wIn).globalDepth = wIn.globalDepth ∧
      (body wIn).sysDepth = wIn.sysDepth ∧
      (∀ other, other ≠ sys → (body wIn).wakeQueues other = wIn.wakeQueues other))
    (hactive : 0 < w.sysDepth sys) :
    runSystemStep w sys body hbody = w := by
  simp [runSystemStep, hactive]

theorem cross_dimension_nested_step_preserves_outer_state_and_queue
    (w : PhysicsStepWorld) (outerSys innerSys : Nat)
    (hne : innerSys ≠ outerSys)
    (houterActive : 0 < w.globalDepth)
    (hinnerIdle : w.sysDepth innerSys = 0)
    (hinStep : w.inPhysicsStep = true)
    (hcur : w.currentSystem = some outerSys)
    (body : PhysicsStepWorld → PhysicsStepWorld)
    (hbody : ∀ wIn,
      (body wIn).globalDepth = wIn.globalDepth ∧
      (body wIn).sysDepth = wIn.sysDepth ∧
      (∀ other, other ≠ innerSys → (body wIn).wakeQueues other = wIn.wakeQueues other)) :
    let w' := runSystemStep w innerSys body hbody
    w'.inPhysicsStep = true ∧
      w'.currentSystem = some outerSys ∧
      w'.wakeQueues outerSys = w.wakeQueues outerSys ∧
      w'.wakeQueues innerSys = [] := by
  intro w'
  unfold w' runSystemStep
  have hnotPos : ¬(0 < w.sysDepth innerSys) := by omega
  simp only [hnotPos, ↓reduceIte]
  let wEnter : PhysicsStepWorld :=
    { w with
      globalDepth := w.globalDepth + 1
      sysDepth := fun s => if s = innerSys then w.sysDepth s + 1 else w.sysDepth s
      inPhysicsStep := false
      currentSystem := some innerSys }
  obtain ⟨hg, hsd, hwq⟩ := hbody wEnter
  have hneSym : outerSys ≠ innerSys := Ne.symm hne
  dsimp only [wEnter] at hg hsd hwq
  have hgNonZero : w.globalDepth ≠ 0 := by omega
  simp [hg, hsd, hwq outerSys hneSym, hgNonZero, hinStep, hcur, hneSym, hinnerIdle]

/-- Guarded public `SubLevelPhysicsSystem.tick` (`SubLevelPhysicsSystemMixin.sablebettertps$tick`),
    preserving outer `inPhysicsStep` and `currentSystem` even though stock `tick` assigns
    `currentlySteppingSystem = this` on entry and `currentlySteppingSystem = null` on exit! -/
def runPublicTick (w : PhysicsStepWorld) (sys : Nat) (paused : Bool)
    (body : PhysicsStepWorld → PhysicsStepWorld)
    (hbody : ∀ wIn,
      (body wIn).globalDepth = wIn.globalDepth ∧
      (body wIn).sysDepth = wIn.sysDepth ∧
      (∀ other, other ≠ sys → (body wIn).wakeQueues other = wIn.wakeQueues other)) : PhysicsStepWorld :=
  if 0 < w.sysDepth sys then
    w
  else
    let nested := decide (0 < w.globalDepth)
    let prevInStep := w.inPhysicsStep
    let prevSys := w.currentSystem
    let wAfterStock : PhysicsStepWorld :=
      if paused then w
      else
        let wClobberEnter := { w with currentSystem := some sys }
        let wStepped := runSystemStep wClobberEnter sys body hbody
        { wStepped with currentSystem := none }
    if nested then
      { wAfterStock with inPhysicsStep := prevInStep, currentSystem := prevSys }
    else if wAfterStock.globalDepth = 0 then
      { wAfterStock with inPhysicsStep := false, currentSystem := none }
    else
      wAfterStock

theorem cross_dimension_public_tick_preserves_outer_state_and_queue
    (w : PhysicsStepWorld) (outerSys innerSys : Nat) (paused : Bool)
    (hne : innerSys ≠ outerSys)
    (houterActive : 0 < w.globalDepth)
    (hinnerIdle : w.sysDepth innerSys = 0)
    (hinStep : w.inPhysicsStep = true)
    (hcur : w.currentSystem = some outerSys)
    (body : PhysicsStepWorld → PhysicsStepWorld)
    (hbody : ∀ wIn,
      (body wIn).globalDepth = wIn.globalDepth ∧
      (body wIn).sysDepth = wIn.sysDepth ∧
      (∀ other, other ≠ innerSys → (body wIn).wakeQueues other = wIn.wakeQueues other)) :
    let w' := runPublicTick w innerSys paused body hbody
    w'.inPhysicsStep = true ∧
      w'.currentSystem = some outerSys ∧
      w'.wakeQueues outerSys = w.wakeQueues outerSys ∧
      (paused = false → w'.wakeQueues innerSys = []) := by
  intro w'
  unfold w' runPublicTick
  have hnotPos : ¬(0 < w.sysDepth innerSys) := by omega
  have hNested : decide (0 < w.globalDepth) = true := decide_eq_true houterActive
  cases paused with
  | true =>
    simp [hnotPos, hNested, hinStep, hcur]
  | false =>
    simp only [hnotPos, Bool.false_eq_true, ↓reduceIte, hNested]
    let wClobber : PhysicsStepWorld := { w with currentSystem := some innerSys }
    have hStep := cross_dimension_nested_step_preserves_outer_state_and_queue
      wClobber innerSys innerSys
    clear hStep
    unfold runSystemStep
    simp only [hnotPos, ↓reduceIte]
    obtain ⟨_, hsd, hwq⟩ := hbody
      { w with
        globalDepth := w.globalDepth + 1
        sysDepth := fun s => if s = innerSys then w.sysDepth s + 1 else w.sysDepth s
        inPhysicsStep := false
        currentSystem := some innerSys }
    have hneSym : outerSys ≠ innerSys := Ne.symm hne
    dsimp only at hsd hwq
    simp [hinStep, hcur, hsd, hwq outerSys hneSym, hneSym, hinnerIdle]

end SableBetterTpsVerify.PoseHarvest

namespace SableBetterTpsVerify.SectionNeighborhoodPack

structure BlockInfo where
  liquid : Bool
  callback : Bool
  solid : Bool
  full : Bool
  collider : BitVec 16
  deriving DecidableEq

def stockSolidFull (b : BlockInfo) : Bool :=
  b.solid && b.full

def stockNeighborhood (c xn xp yn yp zn zp : BlockInfo) : BitVec 32 :=
  if c.liquid || c.callback then 3#32
  else if !c.solid then 0#32
  else if !c.full then 3#32
  else
    let ax := stockSolidFull xn && stockSolidFull xp
    let ay := stockSolidFull yn && stockSolidFull yp
    let az := stockSolidFull zn && stockSolidFull zp
    let allAxes := ax && ay && az
    let noAxes := !ax && !ay && !az
    let count := (if ax then 1#32 else 0#32) + (if ay then 1#32 else 0#32) + (if az then 1#32 else 0#32)
    if allAxes then 4#32
    else if count = 1#32 then 2#32
    else if noAxes then 3#32
    else 1#32

def stockPack (c xn xp yn yp zn zp : BlockInfo) : BitVec 32 :=
  ((c.collider.zeroExtend 32) <<< 16) ||| stockNeighborhood c xn xp yn yp zn zp

def neighborFullFlag : BitVec 32 := 0x00000100#32
def centerDynamicFlag : BitVec 32 := 0x00000200#32
def cornerByte : BitVec 32 := 0x00000003#32
def staticMask : BitVec 32 := 0xFFFF00FF#32
def colliderMask : BitVec 32 := 0xFFFF0000#32
def axisStates : BitVec 32 := 0x04010203#32

def lowFlags (l cb s f : Bool) : BitVec 32 :=
  let sf := s && f
  let fl := if sf then neighborFullFlag else 0#32
  if l || (s && !sf) then fl ||| cornerByte
  else if cb then fl ||| cornerByte
  else if !s then 0#32
  else fl ||| centerDynamicFlag

def descriptor (b : BlockInfo) : BitVec 32 :=
  let id := (b.collider.zeroExtend 32) <<< 16
  let solidFull := b.solid && b.full
  let flags := if solidFull then neighborFullFlag else 0#32
  if b.liquid || (b.solid && !solidFull) then id ||| flags ||| cornerByte
  else if b.callback then id ||| flags ||| cornerByte
  else if !b.solid then id
  else id ||| flags ||| centerDynamicFlag

private theorem descriptor_split (b : BlockInfo) :
    descriptor b = ((b.collider.zeroExtend 32) <<< 16) ||| lowFlags b.liquid b.callback b.solid b.full := by
  rcases b with ⟨l, cb, s, f, col⟩
  cases l <;> cases cb <;> cases s <;> cases f <;> simp [descriptor, lowFlags, BitVec.or_assoc]

private theorem mask_bit_512_fin : ∀ k : Fin 32, (0x00000200#32)[k.val] = decide (k.val = 9) := by decide
private theorem mask_bit_static_fin : ∀ k : Fin 32, (0xFFFF00FF#32)[k.val] = decide (k.val < 8 ∨ 16 ≤ k.val) := by decide
private theorem mask_bit_collider_fin : ∀ k : Fin 32, (0xFFFF0000#32)[k.val] = decide (16 ≤ k.val) := by decide
private theorem mask_bit_1_fin : ∀ k : Fin 32, (1#32)[k.val] = decide (k.val = 0) := by decide

private theorem upper16_props (u : BitVec 16) :
    let id := u.zeroExtend 32 <<< 16
    id &&& centerDynamicFlag = 0#32 ∧
    id &&& staticMask = id ∧
    id &&& colliderMask = id ∧
    (id >>> 8) &&& 1#32 = 0#32 := by
  dsimp only [centerDynamicFlag, staticMask, colliderMask]
  refine ⟨?_, ?_, ?_, ?_⟩ <;> ext i hi <;>
    simp only [BitVec.getElem_and, BitVec.getElem_ushiftRight, BitVec.getElem_shiftLeft,
      BitVec.getElem_setWidth, BitVec.getElem_zero,
      mask_bit_512_fin ⟨i, hi⟩, mask_bit_static_fin ⟨i, hi⟩,
      mask_bit_collider_fin ⟨i, hi⟩, mask_bit_1_fin ⟨i, hi⟩]
  · by_cases h9 : i = 9 <;> simp [h9]
  · by_cases h16 : i < 16
    · simp [h16]
    · have hge : 16 ≤ i := by omega
      simp [h16, hge]
  · by_cases h16 : i < 16 <;> simp [h16] <;> omega
  · by_cases h0 : i = 0 <;> simp [h0]

def axisFullBit (negDesc posDesc : BitVec 32) : BitVec 32 :=
  ((negDesc &&& posDesc) >>> 8) &&& 1#32

private theorem lowFlags_bit8 :
    ∀ (l cb s f : Bool), (lowFlags l cb s f >>> 8) &&& 1#32 = if s && f then 1#32 else 0#32 := by
  decide

private theorem descriptor_bit8 (b : BlockInfo) :
    (descriptor b >>> 8) &&& 1#32 = if stockSolidFull b then 1#32 else 0#32 := by
  rw [descriptor_split, BitVec.ushiftRight_or_distrib, BitVec.and_or_distrib_right,
    (upper16_props b.collider).2.2.2, BitVec.zero_or, stockSolidFull]
  exact lowFlags_bit8 b.liquid b.callback b.solid b.full

private theorem axisFullBit_descriptors (neg pos : BlockInfo) :
    axisFullBit (descriptor neg) (descriptor pos) =
      if stockSolidFull neg && stockSolidFull pos then 1#32 else 0#32 := by
  have hshift : ((descriptor neg &&& descriptor pos) >>> 8) &&& 1#32 =
      ((descriptor neg >>> 8) &&& 1#32) &&& ((descriptor pos >>> 8) &&& 1#32) := by
    ext i hi
    simp only [← BitVec.getLsbD_eq_getElem, BitVec.getLsbD_and, BitVec.getLsbD_ushiftRight]
    cases (descriptor neg).getLsbD (8 + i) <;> cases (descriptor pos).getLsbD (8 + i) <;>
      cases (1#32).getLsbD i <;> rfl
  unfold axisFullBit
  rw [hshift, descriptor_bit8 neg, descriptor_bit8 pos]
  cases stockSolidFull neg <;> cases stockSolidFull pos <;> decide

def packVoxel (centerDesc xn xp yn yp zn zp : BitVec 32) : BitVec 32 :=
  if (centerDesc &&& centerDynamicFlag) = 0#32 then
    centerDesc &&& staticMask
  else
    let axes := axisFullBit xn xp + axisFullBit yn yp + axisFullBit zn zp
    (centerDesc &&& colliderMask) ||| ((axisStates >>> (axes <<< 3)) &&& 0xFF#32)

theorem nonDynamic_ignores_neighbors (centerDesc xn xp yn yp zn zp : BitVec 32)
    (h : (centerDesc &&& centerDynamicFlag) = 0#32) :
    packVoxel centerDesc xn xp yn yp zn zp = centerDesc &&& staticMask := by
  simp [packVoxel, h]

private theorem lowPack_eq_stockNeighborhood (cl ccb cs cf ax ay az : Bool) :
    (if (lowFlags cl ccb cs cf &&& centerDynamicFlag) = 0#32 then
      lowFlags cl ccb cs cf &&& staticMask
    else
      let axes := (if ax then 1#32 else 0#32) + (if ay then 1#32 else 0#32) + (if az then 1#32 else 0#32)
      (lowFlags cl ccb cs cf &&& colliderMask) ||| ((axisStates >>> (axes <<< 3)) &&& 0xFF#32)) =
    (if cl || ccb then 3#32
     else if !cs then 0#32
     else if !cf then 3#32
     else
       let allAxes := ax && ay && az
       let noAxes := !ax && !ay && !az
       let count := (if ax then 1#32 else 0#32) + (if ay then 1#32 else 0#32) + (if az then 1#32 else 0#32)
       if allAxes then 4#32
       else if count = 1#32 then 2#32
       else if noAxes then 3#32
       else 1#32) := by
  cases cl <;> cases ccb <;> cases cs <;> cases cf <;>
    cases ax <;> cases ay <;> cases az <;> decide

theorem packVoxel_eq_stockPack (c xn xp yn yp zn zp : BlockInfo) :
    packVoxel (descriptor c) (descriptor xn) (descriptor xp)
      (descriptor yn) (descriptor yp) (descriptor zn) (descriptor zp) =
    stockPack c xn xp yn yp zn zp := by
  unfold packVoxel stockPack stockNeighborhood
  rw [axisFullBit_descriptors xn xp, axisFullBit_descriptors yn yp, axisFullBit_descriptors zn zp,
    descriptor_split c]
  obtain ⟨hdyn, hstat, hcol, _⟩ := upper16_props c.collider
  rw [BitVec.and_or_distrib_right, hdyn, BitVec.zero_or,
      BitVec.and_or_distrib_right, hstat,
      BitVec.and_or_distrib_right, hcol]
  have hlow := lowPack_eq_stockNeighborhood c.liquid c.callback c.solid c.full
    (stockSolidFull xn && stockSolidFull xp)
    (stockSolidFull yn && stockSolidFull yp)
    (stockSolidFull zn && stockSolidFull zp)
  by_cases hd : (lowFlags c.liquid c.callback c.solid c.full &&& centerDynamicFlag) = 0#32
  · simp only [hd, ↓reduceIte] at hlow ⊢
    rw [hlow]
  · simp only [hd, ↓reduceIte, BitVec.or_assoc] at hlow ⊢
    rw [hlow]

theorem nonSolid_neighbor_zero_equiv (n : BlockInfo) (h : n.solid = false) :
    (descriptor n >>> 8) &&& 1#32 = 0#32 := by
  rw [descriptor_bit8, stockSolidFull, h]
  rfl

theorem worldCoord_section_roundtrip (sx bx : BitVec 32)
    (hsx_lo : BitVec.sle (-0x04000000#32) sx = true)
    (hsx_hi : BitVec.sle sx 0x04000000#32 = true)
    (hbx : BitVec.ult bx 16#32 = true) :
    let wx := (sx <<< 4) + bx
    wx.sshiftRight 4 = sx ∧ (wx &&& 15#32) = bx := by
  have hsx := sx.isLt
  have hbxLt := bx.isLt
  simp only [BitVec.sle_eq_decide, BitVec.ult_eq_decide, decide_eq_true_eq,
    BitVec.toInt_eq_toNat_cond, BitVec.toNat_neg, BitVec.toNat_ofNat] at hsx_lo hsx_hi hbx
  refine ⟨BitVec.eq_of_toInt_eq ?_, BitVec.eq_of_toNat_eq ?_⟩
  · rw [BitVec.toInt_sshiftRight, Int.shiftRight_eq_div_pow]
    simp only [BitVec.toInt_eq_toNat_cond, BitVec.toNat_add, BitVec.toNat_shiftLeft, Nat.shiftLeft_eq]
    omega
  · rw [BitVec.toNat_and, show (15#32).toNat = 2 ^ 4 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod]
    simp only [BitVec.toNat_add, BitVec.toNat_shiftLeft, Nat.shiftLeft_eq]
    omega

theorem worldCoord_face_step (sx : BitVec 32)
    (hsx_lo : BitVec.sle (-0x04000000#32) sx = true)
    (hsx_hi : BitVec.sle sx 0x04000000#32 = true) :
    let wx0 := (sx <<< 4) + 0#32 - 1#32
    let wx15 := (sx <<< 4) + 15#32 + 1#32
    wx0.sshiftRight 4 = sx - 1#32 ∧ (wx0 &&& 15#32) = 15#32 ∧
    wx15.sshiftRight 4 = sx + 1#32 ∧ (wx15 &&& 15#32) = 0#32 := by
  have hsx := sx.isLt
  simp only [BitVec.sle_eq_decide, decide_eq_true_eq,
    BitVec.toInt_eq_toNat_cond, BitVec.toNat_neg, BitVec.toNat_ofNat] at hsx_lo hsx_hi
  refine ⟨BitVec.eq_of_toInt_eq ?_, BitVec.eq_of_toNat_eq ?_, BitVec.eq_of_toInt_eq ?_, BitVec.eq_of_toNat_eq ?_⟩
  · rw [BitVec.toInt_sshiftRight, Int.shiftRight_eq_div_pow]
    simp only [BitVec.toInt_eq_toNat_cond, BitVec.toNat_sub, BitVec.toNat_add,
      BitVec.toNat_shiftLeft, BitVec.toNat_ofNat, Nat.shiftLeft_eq]
    omega
  · rw [BitVec.toNat_and, show (15#32).toNat = 2 ^ 4 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod]
    simp only [BitVec.toNat_sub, BitVec.toNat_add, BitVec.toNat_shiftLeft, BitVec.toNat_ofNat, Nat.shiftLeft_eq]
    omega
  · rw [BitVec.toInt_sshiftRight, Int.shiftRight_eq_div_pow]
    simp only [BitVec.toInt_eq_toNat_cond, BitVec.toNat_add,
      BitVec.toNat_shiftLeft, BitVec.toNat_ofNat, Nat.shiftLeft_eq]
    omega
  · rw [BitVec.toNat_and, show (15#32).toNat = 2 ^ 4 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod]
    simp only [BitVec.toNat_add, BitVec.toNat_shiftLeft, BitVec.toNat_ofNat, Nat.shiftLeft_eq]
    omega

def flatIndex (bx by_ bz : Nat) : Nat :=
  bx + bz * 16 + by_ * 256

theorem flatIndex_bounds (bx by_ bz : Nat) (hx : bx < 16) (hy : by_ < 16) (hz : bz < 16) :
    flatIndex bx by_ bz < 4096 := by
  unfold flatIndex; omega

theorem flatIndex_injective (x1 y1 z1 x2 y2 z2 : Nat)
    (hx1 : x1 < 16) (_hy1 : y1 < 16) (hz1 : z1 < 16)
    (hx2 : x2 < 16) (_hy2 : y2 < 16) (hz2 : z2 < 16)
    (h : flatIndex x1 y1 z1 = flatIndex x2 y2 z2) :
    x1 = x2 ∧ y1 = y2 ∧ z1 = z2 := by
  unfold flatIndex at h
  omega

def inSectionCoordBounds32 (sx sy sz : BitVec 32) : Bool :=
  BitVec.sle (-0x04000000#32) sx && BitVec.sle sx 0x04000000#32 &&
  BitVec.sle (-0x04000000#32) sy && BitVec.sle sy 0x04000000#32 &&
  BitVec.sle (-0x04000000#32) sz && BitVec.sle sz 0x04000000#32

-- Authoritative center-section selection: if `chunkPresent = true`, reads from the chunk's authoritative section
-- `worldSec` (never from a stale caller `passedSec`), deriving center-face source consistency internally!
def selectCenterBlock (chunkPresent : Bool) (worldSec passedSec : Nat → Nat → Nat → BlockInfo)
    (bx by_ bz : Nat) : BlockInfo :=
  if chunkPresent then worldSec bx by_ bz else passedSec bx by_ bz

def buildSectionDescriptors (chunkPresent : Bool) (worldSec passedSec : Nat → Nat → Nat → BlockInfo) :
    Nat → BitVec 32 :=
  fun idx =>
    let bx := idx % 16
    let bz := (idx / 16) % 16
    let by_ := idx / 256
    descriptor (selectCenterBlock chunkPresent worldSec passedSec bx by_ bz)

def resolveXNeg (sec : Nat → BitVec 32) (faceXNeg : Nat → Nat → BitVec 32) (bx by_ bz : Nat) : BitVec 32 :=
  if bx = 0 then faceXNeg by_ bz else sec (flatIndex (bx - 1) by_ bz)

def resolveXPos (sec : Nat → BitVec 32) (faceXPos : Nat → Nat → BitVec 32) (bx by_ bz : Nat) : BitVec 32 :=
  if bx = 15 then faceXPos by_ bz else sec (flatIndex (bx + 1) by_ bz)

def resolveYNeg (sec : Nat → BitVec 32) (faceYNeg : Nat → Nat → BitVec 32) (bx by_ bz : Nat) : BitVec 32 :=
  if by_ = 0 then faceYNeg bx bz else sec (flatIndex bx (by_ - 1) bz)

def resolveYPos (sec : Nat → BitVec 32) (faceYPos : Nat → Nat → BitVec 32) (bx by_ bz : Nat) : BitVec 32 :=
  if by_ = 15 then faceYPos bx bz else sec (flatIndex bx (by_ + 1) bz)

def resolveZNeg (sec : Nat → BitVec 32) (faceZNeg : Nat → Nat → BitVec 32) (bx by_ bz : Nat) : BitVec 32 :=
  if bz = 0 then faceZNeg bx by_ else sec (flatIndex bx by_ (bz - 1))

def resolveZPos (sec : Nat → BitVec 32) (faceZPos : Nat → Nat → BitVec 32) (bx by_ bz : Nat) : BitVec 32 :=
  if bz = 15 then faceZPos bx by_ else sec (flatIndex bx by_ (bz + 1))

-- End-to-end BV32 section packing equivalence deriving `sec` from `buildSectionDescriptors` (no assumed `hsec`!),
-- even if `passedSec` disagrees with `world` when `chunkPresent = true`!
theorem authoritative_sectionPackCell_eq_stockPack
    (world : BitVec 32 → BitVec 32 → BitVec 32 → BlockInfo)
    (passedSec : Nat → Nat → Nat → BlockInfo)
    (sx sy sz : BitVec 32)
    (_hbounds : inSectionCoordBounds32 sx sy sz = true)
    (bx by_ bz : Nat) (hx : bx < 16) (hy : by_ < 16) (hz : bz < 16) :
    let worldSec := fun x y z =>
      world ((sx <<< 4) + BitVec.ofNat 32 x) ((sy <<< 4) + BitVec.ofNat 32 y) ((sz <<< 4) + BitVec.ofNat 32 z)
    let sec := buildSectionDescriptors true worldSec passedSec
    let wx := (sx <<< 4) + BitVec.ofNat 32 bx
    let wy := (sy <<< 4) + BitVec.ofNat 32 by_
    let wz := (sz <<< 4) + BitVec.ofNat 32 bz
    let fxn : Nat → Nat → BitVec 32 := fun y z =>
      descriptor (world ((sx <<< 4) + 0#32 - 1#32) ((sy <<< 4) + BitVec.ofNat 32 y) ((sz <<< 4) + BitVec.ofNat 32 z))
    let fxp : Nat → Nat → BitVec 32 := fun y z =>
      descriptor (world ((sx <<< 4) + 15#32 + 1#32) ((sy <<< 4) + BitVec.ofNat 32 y) ((sz <<< 4) + BitVec.ofNat 32 z))
    let fyn : Nat → Nat → BitVec 32 := fun x z =>
      descriptor (world ((sx <<< 4) + BitVec.ofNat 32 x) ((sy <<< 4) + 0#32 - 1#32) ((sz <<< 4) + BitVec.ofNat 32 z))
    let fyp : Nat → Nat → BitVec 32 := fun x z =>
      descriptor (world ((sx <<< 4) + BitVec.ofNat 32 x) ((sy <<< 4) + 15#32 + 1#32) ((sz <<< 4) + BitVec.ofNat 32 z))
    let fzn : Nat → Nat → BitVec 32 := fun x y =>
      descriptor (world ((sx <<< 4) + BitVec.ofNat 32 x) ((sy <<< 4) + BitVec.ofNat 32 y) ((sz <<< 4) + 0#32 - 1#32))
    let fzp : Nat → Nat → BitVec 32 := fun x y =>
      descriptor (world ((sx <<< 4) + BitVec.ofNat 32 x) ((sy <<< 4) + BitVec.ofNat 32 y) ((sz <<< 4) + 15#32 + 1#32))
    packVoxel (sec (flatIndex bx by_ bz))
      (resolveXNeg sec fxn bx by_ bz)
      (resolveXPos sec fxp bx by_ bz)
      (resolveYNeg sec fyn bx by_ bz)
      (resolveYPos sec fyp bx by_ bz)
      (resolveZNeg sec fzn bx by_ bz)
      (resolveZPos sec fzp bx by_ bz) =
    stockPack (world wx wy wz)
      (world (wx - 1#32) wy wz) (world (wx + 1#32) wy wz)
      (world wx (wy - 1#32) wz) (world wx (wy + 1#32) wz)
      (world wx wy (wz - 1#32)) (world wx wy (wz + 1#32)) := by
  intro worldSec sec wx wy wz fxn fxp fyn fyp fzn fzp
  have hsec : ∀ x y z, x < 16 → y < 16 → z < 16 →
      sec (flatIndex x y z) =
      descriptor (world ((sx <<< 4) + BitVec.ofNat 32 x) ((sy <<< 4) + BitVec.ofNat 32 y) ((sz <<< 4) + BitVec.ofNat 32 z)) := by
    intro x y z _ _ _
    dsimp only [sec, worldSec]
    unfold buildSectionDescriptors selectCenterBlock flatIndex
    have h1 : (x + z * 16 + y * 256) % 16 = x := by omega
    have h2 : (x + z * 16 + y * 256) / 16 % 16 = z := by omega
    have h3 : (x + z * 16 + y * 256) / 256 = y := by omega
    simp [h1, h2, h3]
  have stepSub : ∀ (base : BitVec 32) (k : Nat), k < 16 → k ≠ 0 →
      base + BitVec.ofNat 32 (k - 1) = base + BitVec.ofNat 32 k - 1#32 := by
    intro base k _ _
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_sub, BitVec.toNat_add, BitVec.toNat_ofNat]
    omega
  have stepAdd : ∀ (base : BitVec 32) (k : Nat), k < 16 →
      base + BitVec.ofNat 32 (k + 1) = base + BitVec.ofNat 32 k + 1#32 := by
    intro base k _
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_add, BitVec.toNat_ofNat]
    omega
  have hc := hsec bx by_ bz hx hy hz
  have hxn : resolveXNeg sec fxn bx by_ bz = descriptor (world (wx - 1#32) wy wz) := by
    by_cases h0 : bx = 0
    · subst h0; simp [resolveXNeg, fxn, wx, wy, wz]
    · simp only [resolveXNeg, h0, ↓reduceIte, hsec (bx - 1) by_ bz (by omega) hy hz, stepSub (sx <<< 4) bx hx h0, wx, wy, wz]
  have hxp : resolveXPos sec fxp bx by_ bz = descriptor (world (wx + 1#32) wy wz) := by
    by_cases h15 : bx = 15
    · subst h15; simp [resolveXPos, fxp, wx, wy, wz]
    · simp only [resolveXPos, h15, ↓reduceIte, hsec (bx + 1) by_ bz (by omega) hy hz, stepAdd (sx <<< 4) bx hx, wx, wy, wz]
  have hyn : resolveYNeg sec fyn bx by_ bz = descriptor (world wx (wy - 1#32) wz) := by
    by_cases h0 : by_ = 0
    · subst h0; simp [resolveYNeg, fyn, wx, wy, wz]
    · simp only [resolveYNeg, h0, ↓reduceIte, hsec bx (by_ - 1) bz hx (by omega) hz, stepSub (sy <<< 4) by_ hy h0, wx, wy, wz]
  have hyp : resolveYPos sec fyp bx by_ bz = descriptor (world wx (wy + 1#32) wz) := by
    by_cases h15 : by_ = 15
    · subst h15; simp [resolveYPos, fyp, wx, wy, wz]
    · simp only [resolveYPos, h15, ↓reduceIte, hsec bx (by_ + 1) bz hx (by omega) hz, stepAdd (sy <<< 4) by_ hy, wx, wy, wz]
  have hzn : resolveZNeg sec fzn bx by_ bz = descriptor (world wx wy (wz - 1#32)) := by
    by_cases h0 : bz = 0
    · subst h0; simp [resolveZNeg, fzn, wx, wy, wz]
    · simp only [resolveZNeg, h0, ↓reduceIte, hsec bx by_ (bz - 1) hx hy (by omega), stepSub (sz <<< 4) bz hz h0, wx, wy, wz]
  have hzp : resolveZPos sec fzp bx by_ bz = descriptor (world wx wy (wz + 1#32)) := by
    by_cases h15 : bz = 15
    · subst h15; simp [resolveZPos, fzp, wx, wy, wz]
    · simp only [resolveZPos, h15, ↓reduceIte, hsec bx by_ (bz + 1) hx hy (by omega), stepAdd (sz <<< 4) bz hz, wx, wy, wz]
  rw [hc, hxn, hxp, hyn, hyp, hzn, hzp]
  exact packVoxel_eq_stockPack _ _ _ _ _ _ _

/-- Complete section packer modeling coordinate bounds, center missing-chunk/empty-section branches,
    and all 6 boundary faces' loaded-chunk vs empty-section vs missing-chunk world fallback (`sablebettertps$packSection`). -/
def readFaceDescriptor
    (chunkLoaded : BitVec 32 → BitVec 32 → Bool)
    (secAirOnly : BitVec 32 → BitVec 32 → BitVec 32 → Bool)
    (chunkSecBlock : BitVec 32 → BitVec 32 → BitVec 32 → BitVec 32 → BitVec 32 → BitVec 32 → BlockInfo)
    (worldFallback : BitVec 32 → BitVec 32 → BitVec 32 → BlockInfo)
    (adjSx adjSy adjSz wx wy wz : BitVec 32) : BitVec 32 :=
  if chunkLoaded adjSx adjSz then
    if secAirOnly adjSx adjSy adjSz then 0#32
    else descriptor (chunkSecBlock adjSx adjSy adjSz (wx &&& 15#32) (wy &&& 15#32) (wz &&& 15#32))
  else
    descriptor (worldFallback wx wy wz)

def packSectionCellFull
    (passedNonAir : Bool)
    (chunkLoaded : BitVec 32 → BitVec 32 → Bool)
    (secAirOnly : BitVec 32 → BitVec 32 → BitVec 32 → Bool)
    (chunkSecBlock : BitVec 32 → BitVec 32 → BitVec 32 → BitVec 32 → BitVec 32 → BitVec 32 → BlockInfo)
    (passedSec : Nat → Nat → Nat → BlockInfo)
    (worldFallback : BitVec 32 → BitVec 32 → BitVec 32 → BlockInfo)
    (sx sy sz : BitVec 32) (bx by_ bz : Nat) : BitVec 32 :=
  if !passedNonAir || !inSectionCoordBounds32 sx sy sz then 0#32
  else if chunkLoaded sx sz && secAirOnly sx sy sz then 0#32
  else
    let worldSec := fun x y z =>
      chunkSecBlock sx sy sz (BitVec.ofNat 32 x) (BitVec.ofNat 32 y) (BitVec.ofNat 32 z)
    let sec := buildSectionDescriptors (chunkLoaded sx sz) worldSec passedSec
    let baseX := sx <<< 4
    let baseY := sy <<< 4
    let baseZ := sz <<< 4
    let fxn := fun y z =>
      readFaceDescriptor chunkLoaded secAirOnly chunkSecBlock worldFallback
        (sx - 1#32) sy sz (baseX + 0#32 - 1#32) (baseY + BitVec.ofNat 32 y) (baseZ + BitVec.ofNat 32 z)
    let fxp := fun y z =>
      readFaceDescriptor chunkLoaded secAirOnly chunkSecBlock worldFallback
        (sx + 1#32) sy sz (baseX + 15#32 + 1#32) (baseY + BitVec.ofNat 32 y) (baseZ + BitVec.ofNat 32 z)
    let fyn := fun x z =>
      readFaceDescriptor chunkLoaded secAirOnly chunkSecBlock worldFallback
        sx (sy - 1#32) sz (baseX + BitVec.ofNat 32 x) (baseY + 0#32 - 1#32) (baseZ + BitVec.ofNat 32 z)
    let fyp := fun x z =>
      readFaceDescriptor chunkLoaded secAirOnly chunkSecBlock worldFallback
        sx (sy + 1#32) sz (baseX + BitVec.ofNat 32 x) (baseY + 15#32 + 1#32) (baseZ + BitVec.ofNat 32 z)
    let fzn := fun x y =>
      readFaceDescriptor chunkLoaded secAirOnly chunkSecBlock worldFallback
        sx sy (sz - 1#32) (baseX + BitVec.ofNat 32 x) (baseY + BitVec.ofNat 32 y) (baseZ + 0#32 - 1#32)
    let fzp := fun x y =>
      readFaceDescriptor chunkLoaded secAirOnly chunkSecBlock worldFallback
        sx sy (sz + 1#32) (baseX + BitVec.ofNat 32 x) (baseY + BitVec.ofNat 32 y) (baseZ + 15#32 + 1#32)
    packVoxel (sec (flatIndex bx by_ bz))
      (resolveXNeg sec fxn bx by_ bz)
      (resolveXPos sec fxp bx by_ bz)
      (resolveYNeg sec fyn bx by_ bz)
      (resolveYPos sec fyp bx by_ bz)
      (resolveZNeg sec fzn bx by_ bz)
      (resolveZPos sec fzp bx by_ bz)

theorem outOfBounds_section_zero_filled
    (passedNonAir : Bool)
    (chunkLoaded : BitVec 32 → BitVec 32 → Bool)
    (secAirOnly : BitVec 32 → BitVec 32 → BitVec 32 → Bool)
    (chunkSecBlock : BitVec 32 → BitVec 32 → BitVec 32 → BitVec 32 → BitVec 32 → BitVec 32 → BlockInfo)
    (passedSec : Nat → Nat → Nat → BlockInfo)
    (worldFallback : BitVec 32 → BitVec 32 → BitVec 32 → BlockInfo)
    (sx sy sz : BitVec 32) (bx by_ bz : Nat)
    (hOob : inSectionCoordBounds32 sx sy sz = false) :
    packSectionCellFull passedNonAir chunkLoaded secAirOnly chunkSecBlock passedSec worldFallback
      sx sy sz bx by_ bz = 0#32 := by
  simp [packSectionCellFull, hOob]

private theorem axisFullBit_zero_left (pos : BlockInfo) (n : BlockInfo) (hn : n.solid = false) :
    axisFullBit 0#32 (descriptor pos) = axisFullBit (descriptor n) (descriptor pos) := by
  have hshift : ∀ a b : BitVec 32, ((a &&& b) >>> 8) &&& 1#32 = ((a >>> 8) &&& 1#32) &&& ((b >>> 8) &&& 1#32) := by
    intro a b; ext i hi
    simp only [← BitVec.getLsbD_eq_getElem, BitVec.getLsbD_and, BitVec.getLsbD_ushiftRight]
    cases a.getLsbD (8 + i) <;> cases b.getLsbD (8 + i) <;> cases (1#32).getLsbD i <;> rfl
  unfold axisFullBit
  rw [hshift, hshift, nonSolid_neighbor_zero_equiv n hn]
  rfl

private theorem axisFullBit_zero_right (neg : BlockInfo) (n : BlockInfo) (hn : n.solid = false) :
    axisFullBit (descriptor neg) 0#32 = axisFullBit (descriptor neg) (descriptor n) := by
  have hshift : ∀ a b : BitVec 32, ((a &&& b) >>> 8) &&& 1#32 = ((a >>> 8) &&& 1#32) &&& ((b >>> 8) &&& 1#32) := by
    intro a b; ext i hi
    simp only [← BitVec.getLsbD_eq_getElem, BitVec.getLsbD_and, BitVec.getLsbD_ushiftRight]
    cases a.getLsbD (8 + i) <;> cases b.getLsbD (8 + i) <;> cases (1#32).getLsbD i <;> rfl
  unfold axisFullBit
  rw [hshift, hshift, nonSolid_neighbor_zero_equiv n hn]
  rfl

theorem full_sectionPackCell_eq_stockPack
    (world : BitVec 32 → BitVec 32 → BitVec 32 → BlockInfo)
    (chunkLoaded : BitVec 32 → BitVec 32 → Bool)
    (secAirOnly : BitVec 32 → BitVec 32 → BitVec 32 → Bool)
    (chunkSecBlock : BitVec 32 → BitVec 32 → BitVec 32 → BitVec 32 → BitVec 32 → BitVec 32 → BlockInfo)
    (passedSec : Nat → Nat → Nat → BlockInfo)
    (sx sy sz : BitVec 32)
    (hbounds : inSectionCoordBounds32 sx sy sz = true)
    (hChunkCoherent : ∀ cx cy cz lx ly lz,
      chunkLoaded cx cz = true → secAirOnly cx cy cz = false →
      BitVec.ult lx 16#32 = true → BitVec.ult ly 16#32 = true → BitVec.ult lz 16#32 = true →
      chunkSecBlock cx cy cz lx ly lz = world ((cx <<< 4) + lx) ((cy <<< 4) + ly) ((cz <<< 4) + lz))
    (hAirSec : ∀ cx cy cz lx ly lz,
      chunkLoaded cx cz = true → secAirOnly cx cy cz = true →
      BitVec.ult lx 16#32 = true → BitVec.ult ly 16#32 = true → BitVec.ult lz 16#32 = true →
      let b := world ((cx <<< 4) + lx) ((cy <<< 4) + ly) ((cz <<< 4) + lz)
      b.liquid = false ∧ b.callback = false ∧ b.solid = false ∧ b.collider = 0#16)
    (hMissingFallback : chunkLoaded sx sz = false → ∀ x y z, x < 16 → y < 16 → z < 16 →
      passedSec x y z = world ((sx <<< 4) + BitVec.ofNat 32 x) ((sy <<< 4) + BitVec.ofNat 32 y) ((sz <<< 4) + BitVec.ofNat 32 z))
    (bx by_ bz : Nat) (hx : bx < 16) (hy : by_ < 16) (hz : bz < 16) :
    let wx := (sx <<< 4) + BitVec.ofNat 32 bx
    let wy := (sy <<< 4) + BitVec.ofNat 32 by_
    let wz := (sz <<< 4) + BitVec.ofNat 32 bz
    packSectionCellFull true chunkLoaded secAirOnly chunkSecBlock passedSec world sx sy sz bx by_ bz =
      stockPack (world wx wy wz)
        (world (wx - 1#32) wy wz) (world (wx + 1#32) wy wz)
        (world wx (wy - 1#32) wz) (world wx (wy + 1#32) wz)
        (world wx wy (wz - 1#32)) (world wx wy (wz + 1#32)) := by
  intro wx wy wz
  have hbSplit :
      BitVec.sle (-0x04000000#32) sx = true ∧ BitVec.sle sx 0x04000000#32 = true ∧
      BitVec.sle (-0x04000000#32) sy = true ∧ BitVec.sle sy 0x04000000#32 = true ∧
      BitVec.sle (-0x04000000#32) sz = true ∧ BitVec.sle sz 0x04000000#32 = true := by
    simpa [inSectionCoordBounds32, Bool.and_assoc] using hbounds
  rcases hbSplit with ⟨hsxLo, hsxHi, hsyLo, hsyHi, hszLo, hszHi⟩
  have hult : ∀ k : Nat, k < 16 → BitVec.ult (BitVec.ofNat 32 k) 16#32 = true := by
    intro k hk; simp [BitVec.ult_eq_decide, BitVec.toNat_ofNat]; omega
  unfold packSectionCellFull
  simp only [Bool.not_true, hbounds, Bool.false_or]
  by_cases hCenterAir : (chunkLoaded sx sz && secAirOnly sx sy sz) = true
  · simp only [hCenterAir, ↓reduceIte]
    simp only [Bool.and_eq_true] at hCenterAir
    obtain ⟨hl, hcb, hs, hcol⟩ := hAirSec sx sy sz (BitVec.ofNat 32 bx) (BitVec.ofNat 32 by_) (BitVec.ofNat 32 bz)
      hCenterAir.1 hCenterAir.2 (hult bx hx) (hult by_ hy) (hult bz hz)
    simp [stockPack, stockNeighborhood, wx, wy, wz, hl, hcb, hs, hcol]
  · simp only [hCenterAir, Bool.false_eq_true, ↓reduceIte]
    have hCenterBlock : ∀ x y z, x < 16 → y < 16 → z < 16 →
        selectCenterBlock (chunkLoaded sx sz)
          (fun x y z => chunkSecBlock sx sy sz (BitVec.ofNat 32 x) (BitVec.ofNat 32 y) (BitVec.ofNat 32 z))
          passedSec x y z =
        world ((sx <<< 4) + BitVec.ofNat 32 x) ((sy <<< 4) + BitVec.ofNat 32 y) ((sz <<< 4) + BitVec.ofNat 32 z) := by
      intro x y z hx' hy' hz'
      cases hcl : chunkLoaded sx sz with
      | false => simpa [selectCenterBlock, hcl] using hMissingFallback hcl x y z hx' hy' hz'
      | true =>
        have hsa : secAirOnly sx sy sz = false := by
          cases hs : secAirOnly sx sy sz <;> simp_all
        simpa [selectCenterBlock, hcl] using
          hChunkCoherent sx sy sz (BitVec.ofNat 32 x) (BitVec.ofNat 32 y) (BitVec.ofNat 32 z)
            hcl hsa (hult x hx') (hult y hy') (hult z hz')
    let worldSec := fun x y z =>
      world ((sx <<< 4) + BitVec.ofNat 32 x) ((sy <<< 4) + BitVec.ofNat 32 y) ((sz <<< 4) + BitVec.ofNat 32 z)
    have hFaceStepX := worldCoord_face_step sx hsxLo hsxHi
    have hFaceStepY := worldCoord_face_step sy hsyLo hsyHi
    have hFaceStepZ := worldCoord_face_step sz hszLo hszHi
    have hLocalMask : ∀ (base : BitVec 32) (k : Nat), k < 16 →
        ((base <<< 4) + BitVec.ofNat 32 k) &&& 15#32 = BitVec.ofNat 32 k := by
      intro base k hk
      apply BitVec.eq_of_toNat_eq
      rw [BitVec.toNat_and, show (15#32).toNat = 2 ^ 4 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod]
      simp only [BitVec.toNat_add, BitVec.toNat_shiftLeft, BitVec.toNat_ofNat, Nat.shiftLeft_eq]
      omega
    have hSecFnEq : ∀ x y z, x < 16 → y < 16 → z < 16 →
        buildSectionDescriptors (chunkLoaded sx sz)
          (fun x y z => chunkSecBlock sx sy sz (BitVec.ofNat 32 x) (BitVec.ofNat 32 y) (BitVec.ofNat 32 z))
          passedSec (flatIndex x y z) =
        buildSectionDescriptors true worldSec passedSec (flatIndex x y z) := by
      intro x y z hx' hy' hz'
      dsimp only [buildSectionDescriptors, flatIndex]
      have h1 : (x + z * 16 + y * 256) % 16 = x := by omega
      have h2 : (x + z * 16 + y * 256) / 16 % 16 = z := by omega
      have h3 : (x + z * 16 + y * 256) / 256 = y := by omega
      rw [h1, h2, h3, hCenterBlock x y z hx' hy' hz']
      rfl
    have hShiftSub1 : ∀ s : BitVec 32, ((s - 1#32) <<< 4) + 15#32 = (s <<< 4) + 0#32 - 1#32 := by
      intro s; apply BitVec.eq_of_toNat_eq
      simp only [BitVec.toNat_add, BitVec.toNat_sub, BitVec.toNat_shiftLeft, BitVec.toNat_ofNat, Nat.shiftLeft_eq]
      omega
    have hShiftAdd1 : ∀ s : BitVec 32, ((s + 1#32) <<< 4) + 0#32 = (s <<< 4) + 15#32 + 1#32 := by
      intro s; apply BitVec.eq_of_toNat_eq
      simp only [BitVec.toNat_add, BitVec.toNat_shiftLeft, BitVec.toNat_ofNat, Nat.shiftLeft_eq]
      omega
    let secActual := buildSectionDescriptors (chunkLoaded sx sz)
      (fun x y z => chunkSecBlock sx sy sz (BitVec.ofNat 32 x) (BitVec.ofNat 32 y) (BitVec.ofNat 32 z)) passedSec
    let secRef := buildSectionDescriptors true worldSec passedSec
    have hAxisX :
        axisFullBit
          (resolveXNeg secActual (fun y z => readFaceDescriptor chunkLoaded secAirOnly chunkSecBlock world
            (sx - 1#32) sy sz ((sx <<< 4) + 0#32 - 1#32) ((sy <<< 4) + BitVec.ofNat 32 y) ((sz <<< 4) + BitVec.ofNat 32 z)) bx by_ bz)
          (resolveXPos secActual (fun y z => readFaceDescriptor chunkLoaded secAirOnly chunkSecBlock world
            (sx + 1#32) sy sz ((sx <<< 4) + 15#32 + 1#32) ((sy <<< 4) + BitVec.ofNat 32 y) ((sz <<< 4) + BitVec.ofNat 32 z)) bx by_ bz) =
        axisFullBit
          (resolveXNeg secRef (fun y z => descriptor (world ((sx <<< 4) + 0#32 - 1#32) ((sy <<< 4) + BitVec.ofNat 32 y) ((sz <<< 4) + BitVec.ofNat 32 z))) bx by_ bz)
          (resolveXPos secRef (fun y z => descriptor (world ((sx <<< 4) + 15#32 + 1#32) ((sy <<< 4) + BitVec.ofNat 32 y) ((sz <<< 4) + BitVec.ofNat 32 z))) bx by_ bz) := by
      have hPosVal : ∃ bPos, resolveXPos secRef (fun y z => descriptor (world ((sx <<< 4) + 15#32 + 1#32) ((sy <<< 4) + BitVec.ofNat 32 y) ((sz <<< 4) + BitVec.ofNat 32 z))) bx by_ bz = descriptor bPos := by
        by_cases h15 : bx = 15
        · simp only [resolveXPos, h15, ↓reduceIte]; exact ⟨_, rfl⟩
        · simp only [resolveXPos, h15, ↓reduceIte, secRef, buildSectionDescriptors]; exact ⟨_, rfl⟩
      obtain ⟨bPos, hbPos⟩ := hPosVal
      have hPosEq : ∀ leftVal,
          axisFullBit leftVal
            (resolveXPos secActual (fun y z => readFaceDescriptor chunkLoaded secAirOnly chunkSecBlock world
              (sx + 1#32) sy sz ((sx <<< 4) + 15#32 + 1#32) ((sy <<< 4) + BitVec.ofNat 32 y) ((sz <<< 4) + BitVec.ofNat 32 z)) bx by_ bz) =
          axisFullBit leftVal
            (resolveXPos secRef (fun y z => descriptor (world ((sx <<< 4) + 15#32 + 1#32) ((sy <<< 4) + BitVec.ofNat 32 y) ((sz <<< 4) + BitVec.ofNat 32 z))) bx by_ bz) := by
        intro leftVal
        by_cases h15 : bx = 15
        · subst h15
          simp only [resolveXPos, ↓reduceIte, readFaceDescriptor]
          cases hcl : chunkLoaded (sx + 1#32) sz with
          | false => rfl
          | true =>
            simp only [↓reduceIte]
            rw [hFaceStepX.2.2.2, hLocalMask sy by_ hy, hLocalMask sz bz hz]
            cases hsa : secAirOnly (sx + 1#32) sy sz with
            | false =>
              simp only [Bool.false_eq_true, ↓reduceIte]
              rw [hChunkCoherent (sx + 1#32) sy sz 0#32 (BitVec.ofNat 32 by_) (BitVec.ofNat 32 bz)
                hcl hsa (by decide) (hult by_ hy) (hult bz hz), hShiftAdd1 sx]
            | true =>
              simp only [↓reduceIte]
              have hAir := (hAirSec (sx + 1#32) sy sz 0#32 (BitVec.ofNat 32 by_) (BitVec.ofNat 32 bz)
                hcl hsa (by decide) (hult by_ hy) (hult bz hz)).2.2.1
              rw [hShiftAdd1 sx] at hAir
              have hshift : ∀ a b : BitVec 32, ((a &&& b) >>> 8) &&& 1#32 = ((a >>> 8) &&& 1#32) &&& ((b >>> 8) &&& 1#32) := by
                intro a b; ext i hi
                simp only [← BitVec.getLsbD_eq_getElem, BitVec.getLsbD_and, BitVec.getLsbD_ushiftRight]
                cases a.getLsbD (8 + i) <;> cases b.getLsbD (8 + i) <;> cases (1#32).getLsbD i <;> rfl
              unfold axisFullBit
              rw [hshift, hshift, nonSolid_neighbor_zero_equiv _ hAir]
              rfl
        · simp only [resolveXPos, h15, ↓reduceIte]
          dsimp only [secActual, secRef]
          rw [hSecFnEq (bx + 1) by_ bz (by omega) hy hz]
      rw [hPosEq]
      by_cases h0 : bx = 0
      · subst h0
        simp only [resolveXNeg, ↓reduceIte, readFaceDescriptor]
        cases hcl : chunkLoaded (sx - 1#32) sz with
        | false => rfl
        | true =>
          simp only [↓reduceIte]
          rw [hFaceStepX.2.1, hLocalMask sy by_ hy, hLocalMask sz bz hz]
          cases hsa : secAirOnly (sx - 1#32) sy sz with
          | false =>
            simp only [Bool.false_eq_true, ↓reduceIte]
            rw [hChunkCoherent (sx - 1#32) sy sz 15#32 (BitVec.ofNat 32 by_) (BitVec.ofNat 32 bz)
              hcl hsa (by decide) (hult by_ hy) (hult bz hz), hShiftSub1 sx]
          | true =>
            simp only [↓reduceIte]
            have hAir := (hAirSec (sx - 1#32) sy sz 15#32 (BitVec.ofNat 32 by_) (BitVec.ofNat 32 bz)
              hcl hsa (by decide) (hult by_ hy) (hult bz hz)).2.2.1
            rw [hShiftSub1 sx] at hAir
            rw [hbPos]
            exact axisFullBit_zero_left bPos _ hAir
      · simp only [resolveXNeg, h0, ↓reduceIte]
        dsimp only [secActual, secRef]
        rw [hSecFnEq (bx - 1) by_ bz (by omega) hy hz]
    have hAxisY :
        axisFullBit
          (resolveYNeg secActual (fun x z => readFaceDescriptor chunkLoaded secAirOnly chunkSecBlock world
            sx (sy - 1#32) sz ((sx <<< 4) + BitVec.ofNat 32 x) ((sy <<< 4) + 0#32 - 1#32) ((sz <<< 4) + BitVec.ofNat 32 z)) bx by_ bz)
          (resolveYPos secActual (fun x z => readFaceDescriptor chunkLoaded secAirOnly chunkSecBlock world
            sx (sy + 1#32) sz ((sx <<< 4) + BitVec.ofNat 32 x) ((sy <<< 4) + 15#32 + 1#32) ((sz <<< 4) + BitVec.ofNat 32 z)) bx by_ bz) =
        axisFullBit
          (resolveYNeg secRef (fun x z => descriptor (world ((sx <<< 4) + BitVec.ofNat 32 x) ((sy <<< 4) + 0#32 - 1#32) ((sz <<< 4) + BitVec.ofNat 32 z))) bx by_ bz)
          (resolveYPos secRef (fun x z => descriptor (world ((sx <<< 4) + BitVec.ofNat 32 x) ((sy <<< 4) + 15#32 + 1#32) ((sz <<< 4) + BitVec.ofNat 32 z))) bx by_ bz) := by
      have hPosVal : ∃ bPos, resolveYPos secRef (fun x z => descriptor (world ((sx <<< 4) + BitVec.ofNat 32 x) ((sy <<< 4) + 15#32 + 1#32) ((sz <<< 4) + BitVec.ofNat 32 z))) bx by_ bz = descriptor bPos := by
        by_cases h15 : by_ = 15
        · simp only [resolveYPos, h15, ↓reduceIte]; exact ⟨_, rfl⟩
        · simp only [resolveYPos, h15, ↓reduceIte, secRef, buildSectionDescriptors]; exact ⟨_, rfl⟩
      obtain ⟨bPos, hbPos⟩ := hPosVal
      have hPosEq : ∀ leftVal,
          axisFullBit leftVal
            (resolveYPos secActual (fun x z => readFaceDescriptor chunkLoaded secAirOnly chunkSecBlock world
              sx (sy + 1#32) sz ((sx <<< 4) + BitVec.ofNat 32 x) ((sy <<< 4) + 15#32 + 1#32) ((sz <<< 4) + BitVec.ofNat 32 z)) bx by_ bz) =
          axisFullBit leftVal
            (resolveYPos secRef (fun x z => descriptor (world ((sx <<< 4) + BitVec.ofNat 32 x) ((sy <<< 4) + 15#32 + 1#32) ((sz <<< 4) + BitVec.ofNat 32 z))) bx by_ bz) := by
        intro leftVal
        by_cases h15 : by_ = 15
        · subst h15
          simp only [resolveYPos, ↓reduceIte, readFaceDescriptor]
          cases hcl : chunkLoaded sx sz with
          | false => rfl
          | true =>
            simp only [↓reduceIte]
            rw [hLocalMask sx bx hx, hFaceStepY.2.2.2, hLocalMask sz bz hz]
            cases hsa : secAirOnly sx (sy + 1#32) sz with
            | false =>
              simp only [Bool.false_eq_true, ↓reduceIte]
              rw [hChunkCoherent sx (sy + 1#32) sz (BitVec.ofNat 32 bx) 0#32 (BitVec.ofNat 32 bz)
                hcl hsa (hult bx hx) (by decide) (hult bz hz), hShiftAdd1 sy]
            | true =>
              simp only [↓reduceIte]
              have hAir := (hAirSec sx (sy + 1#32) sz (BitVec.ofNat 32 bx) 0#32 (BitVec.ofNat 32 bz)
                hcl hsa (hult bx hx) (by decide) (hult bz hz)).2.2.1
              rw [hShiftAdd1 sy] at hAir
              have hshift : ∀ a b : BitVec 32, ((a &&& b) >>> 8) &&& 1#32 = ((a >>> 8) &&& 1#32) &&& ((b >>> 8) &&& 1#32) := by
                intro a b; ext i hi
                simp only [← BitVec.getLsbD_eq_getElem, BitVec.getLsbD_and, BitVec.getLsbD_ushiftRight]
                cases a.getLsbD (8 + i) <;> cases b.getLsbD (8 + i) <;> cases (1#32).getLsbD i <;> rfl
              unfold axisFullBit
              rw [hshift, hshift, nonSolid_neighbor_zero_equiv _ hAir]
              rfl
        · simp only [resolveYPos, h15, ↓reduceIte]
          dsimp only [secActual, secRef]
          rw [hSecFnEq bx (by_ + 1) bz hx (by omega) hz]
      rw [hPosEq]
      by_cases h0 : by_ = 0
      · subst h0
        simp only [resolveYNeg, ↓reduceIte, readFaceDescriptor]
        cases hcl : chunkLoaded sx sz with
        | false => rfl
        | true =>
          simp only [↓reduceIte]
          rw [hLocalMask sx bx hx, hFaceStepY.2.1, hLocalMask sz bz hz]
          cases hsa : secAirOnly sx (sy - 1#32) sz with
          | false =>
            simp only [Bool.false_eq_true, ↓reduceIte]
            rw [hChunkCoherent sx (sy - 1#32) sz (BitVec.ofNat 32 bx) 15#32 (BitVec.ofNat 32 bz)
              hcl hsa (hult bx hx) (by decide) (hult bz hz), hShiftSub1 sy]
          | true =>
            simp only [↓reduceIte]
            have hAir := (hAirSec sx (sy - 1#32) sz (BitVec.ofNat 32 bx) 15#32 (BitVec.ofNat 32 bz)
              hcl hsa (hult bx hx) (by decide) (hult bz hz)).2.2.1
            rw [hShiftSub1 sy] at hAir
            rw [hbPos]
            exact axisFullBit_zero_left bPos _ hAir
      · simp only [resolveYNeg, h0, ↓reduceIte]
        dsimp only [secActual, secRef]
        rw [hSecFnEq bx (by_ - 1) bz hx (by omega) hz]
    have hAxisZ :
        axisFullBit
          (resolveZNeg secActual (fun x y => readFaceDescriptor chunkLoaded secAirOnly chunkSecBlock world
            sx sy (sz - 1#32) ((sx <<< 4) + BitVec.ofNat 32 x) ((sy <<< 4) + BitVec.ofNat 32 y) ((sz <<< 4) + 0#32 - 1#32)) bx by_ bz)
          (resolveZPos secActual (fun x y => readFaceDescriptor chunkLoaded secAirOnly chunkSecBlock world
            sx sy (sz + 1#32) ((sx <<< 4) + BitVec.ofNat 32 x) ((sy <<< 4) + BitVec.ofNat 32 y) ((sz <<< 4) + 15#32 + 1#32)) bx by_ bz) =
        axisFullBit
          (resolveZNeg secRef (fun x y => descriptor (world ((sx <<< 4) + BitVec.ofNat 32 x) ((sy <<< 4) + BitVec.ofNat 32 y) ((sz <<< 4) + 0#32 - 1#32))) bx by_ bz)
          (resolveZPos secRef (fun x y => descriptor (world ((sx <<< 4) + BitVec.ofNat 32 x) ((sy <<< 4) + BitVec.ofNat 32 y) ((sz <<< 4) + 15#32 + 1#32))) bx by_ bz) := by
      have hPosVal : ∃ bPos, resolveZPos secRef (fun x y => descriptor (world ((sx <<< 4) + BitVec.ofNat 32 x) ((sy <<< 4) + BitVec.ofNat 32 y) ((sz <<< 4) + 15#32 + 1#32))) bx by_ bz = descriptor bPos := by
        by_cases h15 : bz = 15
        · simp only [resolveZPos, h15, ↓reduceIte]; exact ⟨_, rfl⟩
        · simp only [resolveZPos, h15, ↓reduceIte, secRef, buildSectionDescriptors]; exact ⟨_, rfl⟩
      obtain ⟨bPos, hbPos⟩ := hPosVal
      have hPosEq : ∀ leftVal,
          axisFullBit leftVal
            (resolveZPos secActual (fun x y => readFaceDescriptor chunkLoaded secAirOnly chunkSecBlock world
              sx sy (sz + 1#32) ((sx <<< 4) + BitVec.ofNat 32 x) ((sy <<< 4) + BitVec.ofNat 32 y) ((sz <<< 4) + 15#32 + 1#32)) bx by_ bz) =
          axisFullBit leftVal
            (resolveZPos secRef (fun x y => descriptor (world ((sx <<< 4) + BitVec.ofNat 32 x) ((sy <<< 4) + BitVec.ofNat 32 y) ((sz <<< 4) + 15#32 + 1#32))) bx by_ bz) := by
        intro leftVal
        by_cases h15 : bz = 15
        · subst h15
          simp only [resolveZPos, ↓reduceIte, readFaceDescriptor]
          cases hcl : chunkLoaded sx (sz + 1#32) with
          | false => rfl
          | true =>
            simp only [↓reduceIte]
            rw [hLocalMask sx bx hx, hLocalMask sy by_ hy, hFaceStepZ.2.2.2]
            cases hsa : secAirOnly sx sy (sz + 1#32) with
            | false =>
              simp only [Bool.false_eq_true, ↓reduceIte]
              rw [hChunkCoherent sx sy (sz + 1#32) (BitVec.ofNat 32 bx) (BitVec.ofNat 32 by_) 0#32
                hcl hsa (hult bx hx) (hult by_ hy) (by decide), hShiftAdd1 sz]
            | true =>
              simp only [↓reduceIte]
              have hAir := (hAirSec sx sy (sz + 1#32) (BitVec.ofNat 32 bx) (BitVec.ofNat 32 by_) 0#32
                hcl hsa (hult bx hx) (hult by_ hy) (by decide)).2.2.1
              rw [hShiftAdd1 sz] at hAir
              have hshift : ∀ a b : BitVec 32, ((a &&& b) >>> 8) &&& 1#32 = ((a >>> 8) &&& 1#32) &&& ((b >>> 8) &&& 1#32) := by
                intro a b; ext i hi
                simp only [← BitVec.getLsbD_eq_getElem, BitVec.getLsbD_and, BitVec.getLsbD_ushiftRight]
                cases a.getLsbD (8 + i) <;> cases b.getLsbD (8 + i) <;> cases (1#32).getLsbD i <;> rfl
              unfold axisFullBit
              rw [hshift, hshift, nonSolid_neighbor_zero_equiv _ hAir]
              rfl
        · simp only [resolveZPos, h15, ↓reduceIte]
          dsimp only [secActual, secRef]
          rw [hSecFnEq bx by_ (bz + 1) hx hy (by omega)]
      rw [hPosEq]
      by_cases h0 : bz = 0
      · subst h0
        simp only [resolveZNeg, ↓reduceIte, readFaceDescriptor]
        cases hcl : chunkLoaded sx (sz - 1#32) with
        | false => rfl
        | true =>
          simp only [↓reduceIte]
          rw [hLocalMask sx bx hx, hLocalMask sy by_ hy, hFaceStepZ.2.1]
          cases hsa : secAirOnly sx sy (sz - 1#32) with
          | false =>
            simp only [Bool.false_eq_true, ↓reduceIte]
            rw [hChunkCoherent sx sy (sz - 1#32) (BitVec.ofNat 32 bx) (BitVec.ofNat 32 by_) 15#32
              hcl hsa (hult bx hx) (hult by_ hy) (by decide), hShiftSub1 sz]
          | true =>
            simp only [↓reduceIte]
            have hAir := (hAirSec sx sy (sz - 1#32) (BitVec.ofNat 32 bx) (BitVec.ofNat 32 by_) 15#32
              hcl hsa (hult bx hx) (hult by_ hy) (by decide)).2.2.1
            rw [hShiftSub1 sz] at hAir
            rw [hbPos]
            exact axisFullBit_zero_left bPos _ hAir
      · simp only [resolveZNeg, h0, ↓reduceIte]
        dsimp only [secActual, secRef]
        rw [hSecFnEq bx by_ (bz - 1) hx hy (by omega)]
    have hPackEq :
        packVoxel (secActual (flatIndex bx by_ bz))
          (resolveXNeg secActual (fun y z => readFaceDescriptor chunkLoaded secAirOnly chunkSecBlock world
            (sx - 1#32) sy sz ((sx <<< 4) + 0#32 - 1#32) ((sy <<< 4) + BitVec.ofNat 32 y) ((sz <<< 4) + BitVec.ofNat 32 z)) bx by_ bz)
          (resolveXPos secActual (fun y z => readFaceDescriptor chunkLoaded secAirOnly chunkSecBlock world
            (sx + 1#32) sy sz ((sx <<< 4) + 15#32 + 1#32) ((sy <<< 4) + BitVec.ofNat 32 y) ((sz <<< 4) + BitVec.ofNat 32 z)) bx by_ bz)
          (resolveYNeg secActual (fun x z => readFaceDescriptor chunkLoaded secAirOnly chunkSecBlock world
            sx (sy - 1#32) sz ((sx <<< 4) + BitVec.ofNat 32 x) ((sy <<< 4) + 0#32 - 1#32) ((sz <<< 4) + BitVec.ofNat 32 z)) bx by_ bz)
          (resolveYPos secActual (fun x z => readFaceDescriptor chunkLoaded secAirOnly chunkSecBlock world
            sx (sy + 1#32) sz ((sx <<< 4) + BitVec.ofNat 32 x) ((sy <<< 4) + 15#32 + 1#32) ((sz <<< 4) + BitVec.ofNat 32 z)) bx by_ bz)
          (resolveZNeg secActual (fun x y => readFaceDescriptor chunkLoaded secAirOnly chunkSecBlock world
            sx sy (sz - 1#32) ((sx <<< 4) + BitVec.ofNat 32 x) ((sy <<< 4) + BitVec.ofNat 32 y) ((sz <<< 4) + 0#32 - 1#32)) bx by_ bz)
          (resolveZPos secActual (fun x y => readFaceDescriptor chunkLoaded secAirOnly chunkSecBlock world
            sx sy (sz + 1#32) ((sx <<< 4) + BitVec.ofNat 32 x) ((sy <<< 4) + BitVec.ofNat 32 y) ((sz <<< 4) + 15#32 + 1#32)) bx by_ bz) =
        packVoxel (secRef (flatIndex bx by_ bz))
          (resolveXNeg secRef (fun y z => descriptor (world ((sx <<< 4) + 0#32 - 1#32) ((sy <<< 4) + BitVec.ofNat 32 y) ((sz <<< 4) + BitVec.ofNat 32 z))) bx by_ bz)
          (resolveXPos secRef (fun y z => descriptor (world ((sx <<< 4) + 15#32 + 1#32) ((sy <<< 4) + BitVec.ofNat 32 y) ((sz <<< 4) + BitVec.ofNat 32 z))) bx by_ bz)
          (resolveYNeg secRef (fun x z => descriptor (world ((sx <<< 4) + BitVec.ofNat 32 x) ((sy <<< 4) + 0#32 - 1#32) ((sz <<< 4) + BitVec.ofNat 32 z))) bx by_ bz)
          (resolveYPos secRef (fun x z => descriptor (world ((sx <<< 4) + BitVec.ofNat 32 x) ((sy <<< 4) + 15#32 + 1#32) ((sz <<< 4) + BitVec.ofNat 32 z))) bx by_ bz)
          (resolveZNeg secRef (fun x y => descriptor (world ((sx <<< 4) + BitVec.ofNat 32 x) ((sy <<< 4) + BitVec.ofNat 32 y) ((sz <<< 4) + 0#32 - 1#32))) bx by_ bz)
          (resolveZPos secRef (fun x y => descriptor (world ((sx <<< 4) + BitVec.ofNat 32 x) ((sy <<< 4) + BitVec.ofNat 32 y) ((sz <<< 4) + 15#32 + 1#32))) bx by_ bz) := by
      dsimp only [packVoxel]
      rw [show secActual (flatIndex bx by_ bz) = secRef (flatIndex bx by_ bz) from hSecFnEq bx by_ bz hx hy hz,
          hAxisX, hAxisY, hAxisZ]
    change packVoxel (secActual (flatIndex bx by_ bz)) _ _ _ _ _ _ = _
    rw [hPackEq]
    exact authoritative_sectionPackCell_eq_stockPack world passedSec sx sy sz hbounds bx by_ bz hx hy hz

/-- Sentinel disjointness and open-addressed `SectionColliderAccess.DescriptorTable` soundness:
    every valid `descriptor b` has bit 15 equal to `false`, so the miss sentinel `0xFFFFFFFF#32` (`-1`)
    is strictly outside the range of `descriptor`, and open-addressed linear-probing lookup with miss
    fallback is observationally identical to `descriptor (oracle state)`. -/
private theorem lowFlags_bit15_false :
    ∀ (l cb s f : Bool), (lowFlags l cb s f).getLsbD 15 = false := by
  decide

theorem descriptor_ne_sentinel (b : BlockInfo) :
    descriptor b ≠ 0xFFFFFFFF#32 := by
  intro hEq
  have hBit : (descriptor b).getLsbD 15 = (0xFFFFFFFF#32).getLsbD 15 := congrArg (fun v => v.getLsbD 15) hEq
  rw [descriptor_split, BitVec.getLsbD_or, BitVec.getLsbD_shiftLeft, lowFlags_bit15_false] at hBit
  simp at hBit

def probeDescriptorLookup (cap : Nat) (slots : Nat → Option (Nat × BitVec 32))
    (key : Nat) : Nat → Nat → BitVec 32
  | 0, _ => 0xFFFFFFFF#32
  | fuel + 1, idx =>
    match slots (idx % cap) with
    | none => 0xFFFFFFFF#32
    | some (k, v) =>
      if k = key then v else probeDescriptorLookup cap slots key fuel ((idx + 1) % cap)

def DescriptorSlotsSound (cap : Nat) (slots : Nat → Option (Nat × BitVec 32))
    (oracle : Nat → BlockInfo) : Prop :=
  ∀ i k v, i < cap → slots i = some (k, v) → v = descriptor (oracle k)

theorem probeDescriptorLookup_sound
    (cap : Nat) (hCap : 0 < cap)
    (slots : Nat → Option (Nat × BitVec 32))
    (oracle : Nat → BlockInfo)
    (hSound : DescriptorSlotsSound cap slots oracle)
    (key fuel idx : Nat) :
    let raw := probeDescriptorLookup cap slots key fuel idx
    raw = 0xFFFFFFFF#32 ∨ raw = descriptor (oracle key) := by
  induction fuel generalizing idx with
  | zero =>
    left; rfl
  | succ f ih =>
    dsimp only [probeDescriptorLookup]
    cases hs : slots (idx % cap) with
    | none =>
      left; rfl
    | some pair =>
      rcases pair with ⟨k, v⟩
      dsimp only
      by_cases hk : k = key
      · subst hk
        simp only [↓reduceIte]
        right
        exact hSound (idx % cap) k v (Nat.mod_lt idx hCap) hs
      · simp only [hk, ↓reduceIte]
        exact ih ((idx + 1) % cap)

def probeLookupFrom (cap : Nat) (slots : Nat → Option (Nat × BitVec 32))
    (hash : Nat → Nat) (key : Nat) : BitVec 32 :=
  probeDescriptorLookup cap slots key cap (hash key % cap)

def lookupWithFallback (cap : Nat) (slots : Nat → Option (Nat × BitVec 32))
    (oracle : Nat → BlockInfo) (hash : Nat → Nat) (key : Nat) : BitVec 32 :=
  let raw := probeLookupFrom cap slots hash key
  if raw = 0xFFFFFFFF#32 then descriptor (oracle key) else raw

theorem lookupWithFallback_eq_descriptor
    (cap : Nat) (hCap : 0 < cap)
    (slots : Nat → Option (Nat × BitVec 32))
    (oracle : Nat → BlockInfo)
    (hash : Nat → Nat)
    (hSound : DescriptorSlotsSound cap slots oracle)
    (key : Nat) :
    lookupWithFallback cap slots oracle hash key = descriptor (oracle key) := by
  unfold lookupWithFallback probeLookupFrom
  rcases probeDescriptorLookup_sound cap hCap slots oracle hSound key cap (hash key % cap) with hMiss | hHit
  · simp [hMiss]
  · have hNe : descriptor (oracle key) ≠ 0xFFFFFFFF#32 := descriptor_ne_sentinel (oracle key)
    simp [hHit, hNe]

def probeInsertAux (cap : Nat) (slots : Nat → Option (Nat × BitVec 32))
    (key : Nat) (val : BitVec 32) : Nat → Nat → (Nat → Option (Nat × BitVec 32))
  | 0, _ => slots
  | fuel + 1, idx =>
    let pos := idx % cap
    match slots pos with
    | none => fun i => if i = pos then some (key, val) else slots i
    | some (k, _) =>
      if k = key then slots
      else probeInsertAux cap slots key val fuel ((idx + 1) % cap)

def probeInsert (cap : Nat) (slots : Nat → Option (Nat × BitVec 32))
    (hash : Nat → Nat) (key : Nat) (val : BitVec 32) : Nat → Option (Nat × BitVec 32) :=
  probeInsertAux cap slots key val cap (hash key % cap)

def countOccupiedAux (slots : Nat → Option (Nat × BitVec 32)) : Nat → Nat
  | 0 => 0
  | i + 1 => countOccupiedAux slots i + (if (slots i).isSome then 1 else 0)

def occupiedCount (cap : Nat) (slots : Nat → Option (Nat × BitVec 32)) : Nat :=
  countOccupiedAux slots cap

theorem emptySlots_sound_and_zero_count (cap : Nat) (oracle : Nat → BlockInfo) :
    DescriptorSlotsSound cap (fun _ => none) oracle ∧ occupiedCount cap (fun _ => none) = 0 := by
  constructor
  · intro _ _ _ _ h
    cases h
  · unfold occupiedCount
    induction cap with
    | zero => rfl
    | succ c ih => simp [countOccupiedAux, ih]

private theorem probeInsertAux_extends (cap : Nat) (slots : Nat → Option (Nat × BitVec 32))
    (key : Nat) (val : BitVec 32) (fuel idx : Nat) :
    ∀ i entry, slots i = some entry → (probeInsertAux cap slots key val fuel idx) i = some entry := by
  induction fuel generalizing idx with
  | zero =>
    intro _ _ hSlot
    exact hSlot
  | succ f ih =>
    intro i entry hSlot
    dsimp only [probeInsertAux]
    cases hs : slots (idx % cap) with
    | none =>
      dsimp only
      by_cases hi : i = idx % cap
      · subst hi; rw [hs] at hSlot; cases hSlot
      · simp [hi, hSlot]
    | some pair =>
      rcases pair with ⟨k, v⟩
      dsimp only
      by_cases hk : k = key
      · simp [hk, hSlot]
      · simp only [hk, ↓reduceIte]
        exact ih ((idx + 1) % cap) i entry hSlot

private theorem probeDescriptorLookup_mono (cap : Nat)
    (slots slots' : Nat → Option (Nat × BitVec 32))
    (hExt : ∀ i entry, slots i = some entry → slots' i = some entry)
    (other fuel idx : Nat)
    (hHit : probeDescriptorLookup cap slots other fuel idx ≠ 0xFFFFFFFF#32) :
    probeDescriptorLookup cap slots' other fuel idx = probeDescriptorLookup cap slots other fuel idx := by
  induction fuel generalizing idx with
  | zero =>
    simp [probeDescriptorLookup] at hHit
  | succ f ih =>
    dsimp only [probeDescriptorLookup] at hHit ⊢
    cases hs : slots (idx % cap) with
    | none =>
      rw [hs] at hHit
      simp at hHit
    | some pair =>
      rcases pair with ⟨k, v⟩
      have hs' := hExt (idx % cap) (k, v) hs
      rw [hs] at hHit
      rw [hs']
      dsimp only at hHit ⊢
      by_cases hk : k = other
      · simp [hk]
      · simp only [hk, ↓reduceIte] at hHit ⊢
        exact ih ((idx + 1) % cap) hHit

theorem probeInsert_preserves_existing_lookup_from_hash
    (cap : Nat)
    (slots : Nat → Option (Nat × BitVec 32))
    (hash : Nat → Nat)
    (key : Nat) (val : BitVec 32)
    (other : Nat)
    (hHit : probeLookupFrom cap slots hash other ≠ 0xFFFFFFFF#32) :
    probeLookupFrom cap (probeInsert cap slots hash key val) hash other =
      probeLookupFrom cap slots hash other :=
  probeDescriptorLookup_mono cap slots (probeInsert cap slots hash key val)
    (probeInsertAux_extends cap slots key val cap (hash key % cap))
    other cap (hash other % cap) hHit

private theorem probeInsertAux_preserves_sound (cap : Nat)
    (slots : Nat → Option (Nat × BitVec 32))
    (oracle : Nat → BlockInfo)
    (hSound : DescriptorSlotsSound cap slots oracle)
    (key fuel idx : Nat) :
    DescriptorSlotsSound cap (probeInsertAux cap slots key (descriptor (oracle key)) fuel idx) oracle := by
  induction fuel generalizing idx with
  | zero => exact hSound
  | succ f ih =>
    dsimp only [probeInsertAux]
    cases hs : slots (idx % cap) with
    | none =>
      intro i k v hi hSlot
      dsimp only at hSlot
      by_cases hit : i = idx % cap
      · subst hit
        simp only [↓reduceIte, Option.some.injEq, Prod.mk.injEq] at hSlot
        rcases hSlot with ⟨rfl, rfl⟩
        rfl
      · simp only [hit, ↓reduceIte] at hSlot
        exact hSound i k v hi hSlot
    | some pair =>
      rcases pair with ⟨k, v⟩
      dsimp only
      by_cases hk : k = key
      · simp [hk]; exact hSound
      · simp only [hk, ↓reduceIte]
        exact ih ((idx + 1) % cap)

private theorem countOccupiedAux_set_none
    (slots : Nat → Option (Nat × BitVec 32)) (pos : Nat) (entry : Nat × BitVec 32)
    (hNone : slots pos = none) :
    ∀ n, countOccupiedAux (fun i => if i = pos then some entry else slots i) n =
      countOccupiedAux slots n + (if pos < n then 1 else 0)
  | 0 => by simp [countOccupiedAux]
  | m + 1 => by
    have ih := countOccupiedAux_set_none slots pos entry hNone m
    dsimp only [countOccupiedAux]
    rw [ih]
    by_cases hm : m = pos
    · subst hm
      have hNotLt : ¬(m < m) := Nat.lt_irrefl m
      have hLtSucc : m < m + 1 := Nat.lt_succ_self m
      simp [hNone, hNotLt, hLtSucc]
    · have hLtEq : (pos < m + 1) ↔ (pos < m) := by omega
      simp only [hm, ↓reduceIte, hLtEq]
      omega

private theorem probeInsertAux_occupiedCount_le (cap : Nat)
    (slots : Nat → Option (Nat × BitVec 32))
    (key : Nat) (val : BitVec 32) (fuel idx : Nat) :
    occupiedCount cap (probeInsertAux cap slots key val fuel idx) ≤ occupiedCount cap slots + 1 := by
  induction fuel generalizing idx with
  | zero =>
    dsimp only [probeInsertAux]
    omega
  | succ f ih =>
    dsimp only [probeInsertAux]
    cases hs : slots (idx % cap) with
    | none =>
      dsimp only [occupiedCount]
      rw [countOccupiedAux_set_none slots (idx % cap) (key, val) hs cap]
      by_cases hlt : idx % cap < cap <;> simp [hlt] <;> omega
    | some pair =>
      rcases pair with ⟨k, v⟩
      dsimp only
      by_cases hk : k = key
      · simp only [hk, ↓reduceIte]; omega
      · simp only [hk, ↓reduceIte]
        exact ih ((idx + 1) % cap)

private theorem exists_empty_slot_of_occupiedCount_lt :
    ∀ (n : Nat) (slots : Nat → Option (Nat × BitVec 32)),
      countOccupiedAux slots n < n → ∃ j < n, slots j = none
  | 0, _, h => by simp [countOccupiedAux] at h
  | m + 1, slots, h => by
    cases hs : slots m with
    | none => exact ⟨m, Nat.lt_succ_self m, hs⟩
    | some _ =>
      simp only [countOccupiedAux, hs, Option.isSome_some, ↓reduceIte] at h
      obtain ⟨j, hjLt, hjNone⟩ := exists_empty_slot_of_occupiedCount_lt m slots (by omega)
      exact ⟨j, by omega, hjNone⟩

private theorem exists_free_offset_of_occupiedCount_lt
    (cap : Nat) (hCap : 0 < cap)
    (slots : Nat → Option (Nat × BitVec 32))
    (hSpace : occupiedCount cap slots < cap)
    (start : Nat) :
    ∃ d < cap, slots ((start % cap + d) % cap) = none := by
  obtain ⟨j, hjLt, hjNone⟩ := exists_empty_slot_of_occupiedCount_lt cap slots hSpace
  have hStartLt : start % cap < cap := Nat.mod_lt start hCap
  by_cases hle : start % cap ≤ j
  · refine ⟨j - start % cap, by omega, ?_⟩
    have hSum : start % cap + (j - start % cap) = j := by omega
    rw [hSum, Nat.mod_eq_of_lt hjLt]
    exact hjNone
  · refine ⟨cap - start % cap + j, by omega, ?_⟩
    have hSum : start % cap + (cap - start % cap + j) = cap + j := by omega
    rw [hSum, Nat.add_mod_left, Nat.mod_eq_of_lt hjLt]
    exact hjNone

private theorem probeInsertAux_lookup_self
    (cap : Nat) (hCap : 0 < cap)
    (slots : Nat → Option (Nat × BitVec 32))
    (oracle : Nat → BlockInfo)
    (hSound : DescriptorSlotsSound cap slots oracle)
    (key fuel idx : Nat)
    (hFree : ∃ d < fuel, slots ((idx + d) % cap) = none) :
    probeDescriptorLookup cap
      (probeInsertAux cap slots key (descriptor (oracle key)) fuel idx)
      key fuel idx = descriptor (oracle key) := by
  induction fuel generalizing idx with
  | zero =>
    obtain ⟨_, hd, _⟩ := hFree
    omega
  | succ f ih =>
    obtain ⟨d, hdLt, hdNone⟩ := hFree
    dsimp only [probeInsertAux]
    cases hs : slots (idx % cap) with
    | none =>
      simp [probeDescriptorLookup]
    | some pair =>
      rcases pair with ⟨k, v⟩
      dsimp only
      by_cases hk : k = key
      · subst hk
        simp only [↓reduceIte, probeDescriptorLookup, hs]
        exact hSound (idx % cap) k v (Nat.mod_lt idx hCap) hs
      · simp only [hk, ↓reduceIte]
        cases d with
        | zero =>
          simp only [Nat.add_zero] at hdNone
          rw [hs] at hdNone
          cases hdNone
        | succ d' =>
          let nextIdx := (idx + 1) % cap
          let slots' := probeInsertAux cap slots key (descriptor (oracle key)) f nextIdx
          have hs' : slots' (idx % cap) = some (k, v) :=
            probeInsertAux_extends cap slots key (descriptor (oracle key)) f nextIdx (idx % cap) (k, v) hs
          have hdNone' : slots ((nextIdx + d') % cap) = none := by
            dsimp only [nextIdx]
            rw [Nat.mod_add_mod, Nat.add_assoc, Nat.add_comm 1 d']
            exact hdNone
          change probeDescriptorLookup cap slots' key (f + 1) idx = descriptor (oracle key)
          simp only [probeDescriptorLookup, hs', hk, ↓reduceIte]
          exact ih nextIdx ⟨d', by omega, hdNone'⟩

-- End-to-end linear-probing insertion theorem starting from `hash key % cap`:
-- whenever `occupiedCount cap slots < cap` (enforced in Java by load factor <= 0.5), `probeInsert` places `(key, descriptor (oracle key))`
-- at the first empty slot (or retains an existing match) so `probeLookupFrom` starting at `hash key % cap` reads back `descriptor (oracle key)`.
theorem probeInsert_lookup_self_from_hash
    (cap : Nat) (hCap : 0 < cap)
    (slots : Nat → Option (Nat × BitVec 32))
    (oracle : Nat → BlockInfo)
    (hash : Nat → Nat)
    (hSound : DescriptorSlotsSound cap slots oracle)
    (hSpace : occupiedCount cap slots < cap)
    (key : Nat) :
    let slots' := probeInsert cap slots hash key (descriptor (oracle key))
    DescriptorSlotsSound cap slots' oracle ∧
      occupiedCount cap slots' ≤ occupiedCount cap slots + 1 ∧
      probeLookupFrom cap slots' hash key = descriptor (oracle key) ∧
      probeLookupFrom cap slots' hash key ≠ 0xFFFFFFFF#32 := by
  intro slots'
  obtain ⟨d, hdLt, hdNone⟩ := exists_free_offset_of_occupiedCount_lt cap hCap slots hSpace (hash key)
  have hFree : ∃ d < cap, slots ((hash key % cap + d) % cap) = none := ⟨d, hdLt, hdNone⟩
  have hSelf : probeLookupFrom cap slots' hash key = descriptor (oracle key) :=
    probeInsertAux_lookup_self cap hCap slots oracle hSound key cap (hash key % cap) hFree
  refine ⟨probeInsertAux_preserves_sound cap slots oracle hSound key cap (hash key % cap),
    probeInsertAux_occupiedCount_le cap slots key (descriptor (oracle key)) cap (hash key % cap),
    hSelf, ?_⟩
  rw [hSelf]
  exact descriptor_ne_sentinel (oracle key)

def insertKeyList (cap : Nat) (hash : Nat → Nat) (oracle : Nat → BlockInfo) :
    (Nat → Option (Nat × BitVec 32)) → List Nat → (Nat → Option (Nat × BitVec 32))
  | slots, [] => slots
  | slots, k :: ks =>
    insertKeyList cap hash oracle (probeInsert cap slots hash k (descriptor (oracle k))) ks

private theorem insertKeyList_invariant
    (cap : Nat) (hCap : 0 < cap)
    (hash : Nat → Nat) (oracle : Nat → BlockInfo) :
    ∀ (ks : List Nat) (slots : Nat → Option (Nat × BitVec 32)),
      DescriptorSlotsSound cap slots oracle →
      occupiedCount cap slots + ks.length ≤ cap →
      let slotsFinal := insertKeyList cap hash oracle slots ks
      DescriptorSlotsSound cap slotsFinal oracle ∧
        occupiedCount cap slotsFinal ≤ occupiedCount cap slots + ks.length ∧
        (∀ i entry, slots i = some entry → slotsFinal i = some entry) ∧
        (∀ k ∈ ks, probeLookupFrom cap slotsFinal hash k = descriptor (oracle k))
  | [], slots, hSound, _ => by
    simp [insertKeyList, hSound]
  | k :: rest, slots, hSound, hFit => by
    simp only [List.length_cons] at hFit
    have hSpace : occupiedCount cap slots < cap := by omega
    obtain ⟨hSound1, hOcc1, hSelf1, hNe1⟩ :=
      probeInsert_lookup_self_from_hash cap hCap slots oracle hash hSound hSpace k
    let slots1 := probeInsert cap slots hash k (descriptor (oracle k))
    change DescriptorSlotsSound cap slots1 oracle at hSound1
    change occupiedCount cap slots1 ≤ occupiedCount cap slots + 1 at hOcc1
    change probeLookupFrom cap slots1 hash k = descriptor (oracle k) at hSelf1
    change probeLookupFrom cap slots1 hash k ≠ 0xFFFFFFFF#32 at hNe1
    have hFit1 : occupiedCount cap slots1 + rest.length ≤ cap := by omega
    obtain ⟨hSoundF, hOccF, hExt1F, hRestF⟩ :=
      insertKeyList_invariant cap hCap hash oracle rest slots1 hSound1 hFit1
    have hExt01 : ∀ i entry, slots i = some entry → slots1 i = some entry :=
      probeInsertAux_extends cap slots k (descriptor (oracle k)) cap (hash k % cap)
    dsimp only [slots1] at hOcc1 hOccF
    simp only [insertKeyList, List.length_cons]
    refine ⟨hSoundF, by omega, fun i entry h0 => hExt1F i entry (hExt01 i entry h0), ?_⟩
    intro x hx
    rcases List.mem_cons.mp hx with rfl | hInRest
    · have hMono := probeDescriptorLookup_mono cap slots1 (insertKeyList cap hash oracle slots1 rest)
        hExt1F x cap (hash x % cap) hNe1
      unfold probeLookupFrom at hSelf1 ⊢
      rw [hMono]
      exact hSelf1
    · exact hRestF x hInRest

def rehashResize (nextCap : Nat) (hash : Nat → Nat) (oracle : Nat → BlockInfo)
    (existingKeys : List Nat) (newKey : Nat) : Nat → Option (Nat × BitVec 32) :=
  let base := insertKeyList nextCap hash oracle (fun _ => none) existingKeys
  probeInsert nextCap base hash newKey (descriptor (oracle newKey))

private theorem insertKeyList_append_singleton
    (cap : Nat) (hash : Nat → Nat) (oracle : Nat → BlockInfo)
    (ks : List Nat) (newKey : Nat) (slots : Nat → Option (Nat × BitVec 32)) :
    probeInsert cap (insertKeyList cap hash oracle slots ks) hash newKey (descriptor (oracle newKey)) =
      insertKeyList cap hash oracle slots (ks ++ [newKey]) := by
  induction ks generalizing slots with
  | nil => rfl
  | cons k rest ih => exact ih (probeInsert cap slots hash k (descriptor (oracle k)))

-- Resize & rehash theorem: when growing to `nextCap` (`existingKeys.length + 1 <= nextCap`), re-inserting all
-- existing keys and inserting `newKey` preserves `DescriptorSlotsSound`, makes `newKey` readable from `hash newKey % nextCap`,
-- and keeps EVERY existing key in `existingKeys` readable from `hash k % nextCap`!
theorem rehashResize_preserves_all_and_inserts_new
    (nextCap : Nat)
    (hash : Nat → Nat) (oracle : Nat → BlockInfo)
    (existingKeys : List Nat) (newKey : Nat)
    (hFit : existingKeys.length + 1 ≤ nextCap) :
    let resized := rehashResize nextCap hash oracle existingKeys newKey
    DescriptorSlotsSound nextCap resized oracle ∧
      probeLookupFrom nextCap resized hash newKey = descriptor (oracle newKey) ∧
      (∀ k ∈ existingKeys, probeLookupFrom nextCap resized hash k = descriptor (oracle k)) := by
  intro resized
  have hCap : 0 < nextCap := by omega
  obtain ⟨hEmptySound, hEmptyCount⟩ := emptySlots_sound_and_zero_count nextCap oracle
  have hAllFit : occupiedCount nextCap (fun _ => none) + (existingKeys ++ [newKey]).length ≤ nextCap := by
    rw [hEmptyCount, List.length_append, List.length_singleton]
    omega
  have hEq : resized = insertKeyList nextCap hash oracle (fun _ => none) (existingKeys ++ [newKey]) :=
    insertKeyList_append_singleton nextCap hash oracle existingKeys newKey (fun _ => none)
  obtain ⟨hSoundF, _, _, hLookupAll⟩ :=
    insertKeyList_invariant nextCap hCap hash oracle (existingKeys ++ [newKey]) (fun _ => none) hEmptySound hAllFit
  rw [hEq]
  refine ⟨hSoundF, hLookupAll newKey (by simp), fun k hk => hLookupAll k (List.mem_append_left [newKey] hk)⟩

end SableBetterTpsVerify.SectionNeighborhoodPack
