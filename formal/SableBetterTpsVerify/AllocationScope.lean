-- Java-Source: src/main/java/com/moepus/sablebettertps/assembly/SubLevelRemovalOps.java sha256:baf72ae96bffb751f22cd74b0a30cb7fcc37df36098acb357a93d9d1730a06e0
-- Java-Source: src/main/java/com/moepus/sablebettertps/assembly/RemovalInFlightAccess.java sha256:aaf3990e30f194d6a74ad51edf86de2f1627169cd63a12f76641ef39bde0d412
-- Java-Source: src/main/java/com/moepus/sablebettertps/assembly/SubLevelAllocationTracker.java sha256:6240799e8111f3b6afab2139d2b6cdcfa835628ea5b81dd4bb06a01810382367
-- Java-Source: src/main/java/com/moepus/sablebettertps/mixin/compat/create/SchematicPlacePacketMixin.java sha256:93519f6bd8d797b4dad01957c7e7d7d5b9d70c84c02e5335b6c44541d82750d8
-- Java-Source: src/main/java/com/moepus/sablebettertps/mixin/lifecycle/ServerSubLevelContainerLifecycleMixin.java sha256:6e80627765b8e0508f2fae3532b7ffa878a0853c243becfb33101ce3fd5dc7fb
-- Java-Source: src/main/java/com/moepus/sablebettertps/mixin/lifecycle/SubLevelContainerAllocationMixin.java sha256:4d2358f2e3f226c8c940cc8da34c942580a1a7e30b59a9163ef8f11ab35b488f
-- Java-Source: src/main/java/com/moepus/sablebettertps/mixin/lifecycle/SubLevelContainerLifecycleMixin.java sha256:30d61af0a961236d0f3551e84c3954ef639408b6f50da9cfeae3fcf7d703720f
namespace SableBetterTpsVerify.AllocationScope

-- Scope-based sub-level registration accounting (strictly scoped to sub-level lifecycle, not block inventory moves).
def removeAllocations (ids : List Nat) (live : Nat → Bool) : Nat → Bool :=
  fun id => if id ∈ ids then false else live id

theorem nested_failure_isolated (parent child : List Nat) (live : Nat → Bool)
    (distinct : ∀ id ∈ parent, id ∉ child) :
    (∀ id ∈ parent, removeAllocations child live id = live id) ∧
    (∀ id ∈ child, removeAllocations child live id = false) := by
  refine ⟨fun id h => ?_, fun _ h => ?_⟩
  · simp [removeAllocations, distinct id h]
  · simp [removeAllocations, h]

theorem merged_scope_rollback (parent child : List Nat) (live : Nat → Bool) :
    removeAllocations (parent ++ child) live =
      removeAllocations parent (removeAllocations child live) := by
  funext id
  by_cases h : id ∈ parent <;> simp [removeAllocations, h]

-- LIFO work-queue rollback that drains allocations appended by removal observers while the scope is unwinding.
def drainRollback : Nat → List Nat → List Nat → (Nat → Bool) → (Nat → List Nat) → (Nat → Bool)
  | 0, _, _, live, _ => live
  | _ + 1, [], _, live, _ => live
  | fuel + 1, id :: rest, visited, live, onRemoveAlloc =>
    if id ∈ visited ∨ !live id then
      drainRollback fuel rest visited live onRemoveAlloc
    else
      let spawned := onRemoveAlloc id
      let live' := fun x => if x ∈ spawned then true else if x = id then false else live x
      drainRollback fuel (spawned.reverse ++ rest) (id :: visited) live' onRemoveAlloc

theorem drain_rollback_reclaims_observer_additions
    (a b : Nat) (hne : a ≠ b) (live : Nat → Bool) (ha : live a = true) :
    let onRemove := fun id => if id = a then [b] else []
    let finalLive := drainRollback 3 [a] [] live onRemove
    finalLive a = false ∧ finalLive b = false := by
  have hba : b ≠ a := Ne.symm hne
  simp [drainRollback, ha, hne, hba]

-- Unbounded finite-plot observer chain (`n` sequential observer-triggered allocations, e.g. `n = 65` > 64):
-- without an artificial 64-item budget cap, `drainRollback` reclaims every single spawned instance!
private def chainSpawn (n id : Nat) : List Nat :=
  if id < n then [id + 1] else []

private theorem drainRollback_chain_aux (n : Nat) :
    ∀ (steps cur : Nat) (visited : List Nat) (live : Nat → Bool),
      cur + steps = n →
      (∀ v ∈ visited, v < cur) →
      live cur = true →
      (∀ j, j ≠ cur → live j = false) →
      ∀ k : Nat, drainRollback (steps + 2) [cur] visited live (chainSpawn n) k = false := by
  intro steps
  induction steps with
  | zero =>
    intro cur visited live hSum hVis hCur hOthers k
    have hEq : cur = n := by omega
    subst hEq
    have hNotVis : cur ∉ visited := fun hm => by have := hVis cur hm; omega
    have hStep0 : drainRollback 2 [cur] visited live (chainSpawn cur) k =
        (if k ∈ ([] : List Nat) then true else if k = cur then false else live k) := by
      simp [drainRollback, hNotVis, hCur, chainSpawn]
    rw [hStep0]
    by_cases hkc : k = cur
    · subst hkc; simp
    · simpa [List.not_mem_nil, hkc] using hOthers k hkc
  | succ s ih =>
    intro cur visited live hSum hVis hCur hOthers k
    have hLt : cur < n := by omega
    have hNotVis : cur ∉ visited := fun hm => by have := hVis cur hm; omega
    have hStep : drainRollback (s + 1 + 2) [cur] visited live (chainSpawn n) k =
        drainRollback (s + 2) [cur + 1] (cur :: visited)
          (fun x => if x ∈ [cur + 1] then true else if x = cur then false else live x) (chainSpawn n) k := by
      conv => lhs; unfold drainRollback
      simp only [hNotVis, hCur, Bool.not_true, Bool.false_eq_true, or_self, ↓reduceIte,
        chainSpawn, hLt, List.reverse_singleton, List.singleton_append]
    rw [hStep]
    let live' := fun x => if x ∈ [cur + 1] then true else if x = cur then false else live x
    have hVis' : ∀ v ∈ cur :: visited, v < cur + 1 := by
      intro v hv
      rcases List.mem_cons.mp hv with rfl | hOld
      · omega
      · have := hVis v hOld; omega
    have hCur' : live' (cur + 1) = true := by simp [live']
    have hOthers' : ∀ j, j ≠ cur + 1 → live' j = false := by
      intro j hj
      by_cases hjc : j = cur
      · subst hjc; simp [live']
      · simpa [live', List.mem_singleton, hj, hjc] using hOthers j hjc
    exact ih (cur + 1) (cur :: visited) live' (by omega) hVis' hCur' hOthers' k

theorem drain_rollback_reclaims_arbitrary_observer_chain (n k : Nat) :
    drainRollback (n + 2) [0] [] (fun x => x == 0) (fun id => if id < n then [id + 1] else []) k = false := by
  exact drainRollback_chain_aux n n 0 [] (fun x => x == 0) (by omega) (by simp) rfl
    (fun j hj => beq_false_of_ne hj) k

-- Explicit distinction between `allocateNewSubLevel` (fresh schematic creation recorded in active scope)
-- and `allocateSubLevel(id, x, z, pose)` (archive hydration: cleans partial registration on throw iff `prior = none`).
def cleanupFailedHydration (prior : Option Nat) (partialReg : Option Nat) (live : Nat → Bool) : Nat → Bool :=
  match prior, partialReg with
  | none, some p => fun x => if x = p then false else live x
  | _, _ => live

theorem hydration_failure_preserves_prior_and_cleans_partial (live : Nat → Bool) (existing freshId : Nat) :
    cleanupFailedHydration (some existing) (some existing) live = live ∧
    cleanupFailedHydration none (some freshId) live freshId = false := by
  refine ⟨rfl, ?_⟩
  simp [cleanupFailedHydration]

-- Container multi-index state with instance-generation identity and in-flight removal guard.
structure SubLevelInst where
  instId : Nat
  uuid : Nat
  slot : Nat
  deriving DecidableEq

structure ContainerState where
  grid : Nat → Option SubLevelInst
  byUuid : Nat → Option SubLevelInst
  allList : List SubLevelInst
  occupancy : Nat → Bool
  removing : List Nat

def Consistent (c : ContainerState) : Prop :=
  (∀ s sub, c.grid s = some sub →
    sub.slot = s ∧ c.byUuid sub.uuid = some sub ∧ sub ∈ c.allList ∧ c.occupancy s = true) ∧
  (∀ u sub, c.byUuid u = some sub →
    sub.uuid = u ∧ c.grid sub.slot = some sub ∧ sub ∈ c.allList) ∧
  (∀ sub ∈ c.allList, c.grid sub.slot = some sub ∧ c.byUuid sub.uuid = some sub)

def beginRemove (c : ContainerState) (sub : SubLevelInst) : Bool × ContainerState :=
  if sub.instId ∈ c.removing then
    (false, c)
  else
    (true, { c with removing := sub.instId :: c.removing })

def finalizeRemove (c : ContainerState) (sub : SubLevelInst) (permanent released : Bool) : ContainerState :=
  let grid' := fun s => if s = sub.slot && c.grid s == some sub then none else c.grid s
  let byUuid' := fun u => if u = sub.uuid && c.byUuid u == some sub then none else c.byUuid u
  let allList' := c.allList.filter (· != sub)
  let occupancy' := fun s =>
    if s = sub.slot && grid' s == none && permanent then !released else c.occupancy s
  { grid := grid'
    byUuid := byUuid'
    allList := allList'
    occupancy := occupancy'
    removing := c.removing.filter (· != sub.instId) }

theorem reentrant_remove_noop_when_in_flight (c : ContainerState) (sub : SubLevelInst)
    (hin : sub.instId ∈ c.removing) :
    beginRemove c sub = (false, c) := by
  simp [beginRemove, hin]

theorem reentrant_remove_and_realloc_preserves_consistency
    (c : ContainerState) (a b : SubLevelInst)
    (hcons : Consistent c)
    (haGrid : c.grid a.slot = some a)
    (hdiff : a.instId ≠ b.instId)
    (hslot : b.slot = a.slot)
    (huuid : b.uuid = a.uuid) :
    let mid : ContainerState := {
      grid := fun s => if s = a.slot then some b else c.grid s
      byUuid := fun u => if u = a.uuid then some b else c.byUuid u
      allList := b :: (c.allList.filter (fun x => x.slot != a.slot && x.uuid != a.uuid))
      occupancy := fun s => if s = a.slot then true else c.occupancy s
      removing := a.instId :: c.removing
    }
    let after := finalizeRemove mid a true true
    after.grid a.slot = some b ∧
      after.byUuid a.uuid = some b ∧
      b ∈ after.allList ∧
      a ∉ after.allList ∧
      after.occupancy a.slot = true ∧
      Consistent after := by
  intro mid after
  have neInst : a ≠ b := fun h => hdiff (congrArg SubLevelInst.instId h)
  have ⟨haSlot, haByU, _, _⟩ := hcons.1 a.slot a haGrid
  have hba : b ≠ a := Ne.symm neInst
  have hgridSlot : after.grid a.slot = some b := by simp [after, finalizeRemove, mid, hba]
  have hbyUuid : after.byUuid a.uuid = some b := by simp [after, finalizeRemove, mid, hba]
  have hbMem : b ∈ after.allList := by simp [after, finalizeRemove, mid, hba]
  have haNotMem : a ∉ after.allList := by simp [after, finalizeRemove]
  have hocc : after.occupancy a.slot = true := by
    have hgnone : (after.grid a.slot == none) = false := by simp [hgridSlot]
    change (if a.slot = a.slot && (after.grid a.slot == none) && true then !true else mid.occupancy a.slot) = true
    simp [hgnone, mid]
  refine ⟨hgridSlot, hbyUuid, hbMem, haNotMem, hocc, ?_, ?_, ?_⟩
  · intro s sub hs
    by_cases hss : s = a.slot
    · subst hss
      rw [hgridSlot] at hs
      injection hs with hsub
      subst hsub
      exact ⟨hslot, by simpa [huuid] using hbyUuid, hbMem, hocc⟩
    · have hmid : after.grid s = c.grid s := by simp [after, finalizeRemove, mid, hss]
      rw [hmid] at hs
      obtain ⟨hsl, hbu, hmem, hoc⟩ := hcons.1 s sub hs
      have hneU : sub.uuid ≠ a.uuid := by
        intro heq
        rw [heq] at hbu
        rw [haByU] at hbu
        injection hbu with hsubEq
        exact hss (hsl.symm.trans (hsubEq ▸ rfl))
      have hbuAfter : after.byUuid sub.uuid = some sub := by
        simpa [after, finalizeRemove, mid, hneU] using hbu
      have hneA : sub ≠ a := fun h => hss (hsl.symm.trans (h ▸ rfl))
      have hinAfter : sub ∈ after.allList := by
        simp [after, finalizeRemove, mid, List.mem_filter, hmem, hsl, hss, hneU, hneA]
      have hocAfter : after.occupancy s = true := by
        simpa [after, finalizeRemove, mid, hss] using hoc
      exact ⟨hsl, hbuAfter, hinAfter, hocAfter⟩
  · intro u sub hu
    by_cases huu : u = a.uuid
    · subst huu
      rw [hbyUuid] at hu
      injection hu with hsub
      subst hsub
      exact ⟨huuid, by simpa [hslot] using hgridSlot, hbMem⟩
    · have hmid : after.byUuid u = c.byUuid u := by simp [after, finalizeRemove, mid, huu]
      rw [hmid] at hu
      obtain ⟨huEq, hgs, hmem⟩ := hcons.2.1 u sub hu
      have hneS : sub.slot ≠ a.slot := by
        intro heq
        rw [heq] at hgs
        rw [haGrid] at hgs
        injection hgs with hsubEq
        exact huu (huEq.symm.trans (hsubEq ▸ rfl))
      have hgsAfter : after.grid sub.slot = some sub := by
        simpa [after, finalizeRemove, mid, hneS] using hgs
      have hneA : sub ≠ a := fun h => huu (huEq.symm.trans (h ▸ rfl))
      have hinAfter : sub ∈ after.allList := by
        simp [after, finalizeRemove, mid, List.mem_filter, hmem, huEq, huu, hneS, hneA]
      exact ⟨huEq, hgsAfter, hinAfter⟩
  · intro sub hmem
    simp only [after, finalizeRemove, mid, List.mem_filter, bne_iff_ne] at hmem
    rcases hmem with ⟨hmemMid, _⟩
    rcases List.mem_cons.mp hmemMid with rfl | hrest
    · exact ⟨by simpa [hslot] using hgridSlot, by simpa [huuid] using hbyUuid⟩
    · simp only [List.mem_filter, Bool.and_eq_true, bne_iff_ne] at hrest
      obtain ⟨hmemC, hneS, hneU⟩ := hrest
      obtain ⟨hgs, hbu⟩ := hcons.2.2 sub hmemC
      exact ⟨by simpa [after, finalizeRemove, mid, hneS] using hgs,
             by simpa [after, finalizeRemove, mid, hneU] using hbu⟩

-- Server removal claims `beginRemove` BEFORE `deleteAllEntities` and passes `sub` by instance identity
-- (`ServerSubLevelContainerLifecycleMixin.removeSubLevel` + `sablebettertps$removeClaimed`).
def serverRemoveSubLevel (c : ContainerState) (slot : Nat) (permanent : Bool)
    (onDeleteEntities : ContainerState → Bool × ContainerState) : ContainerState :=
  match c.grid slot with
  | none => c
  | some sub =>
    let (claimed, c1) := beginRemove c sub
    if !claimed then c1
    else if !permanent then
      finalizeRemove c1 sub false true
    else
      let (entitiesReleased, c2) := onDeleteEntities c1
      finalizeRemove c2 sub true entitiesReleased

theorem server_entity_cleanup_blocks_reentrant_remove_and_preserves_realloc
    (c : ContainerState) (a b : SubLevelInst)
    (hcons : Consistent c)
    (haGrid : c.grid a.slot = some a)
    (haNotRem : a.instId ∉ c.removing)
    (hdiff : a.instId ≠ b.instId)
    (hslot : b.slot = a.slot)
    (huuid : b.uuid = a.uuid) :
    -- During `deleteAllEntities`: re-entrant `beginRemove` on `a` is a no-op, and even if `b` is allocated at `a.slot`,
    -- `serverRemoveSubLevel` finalizes `a` by instance identity and leaves `b` intact and consistent!
    let entityHook : ContainerState → Bool × ContainerState := fun cIn =>
      let (_, cReent) := beginRemove cIn a
      (true, {
        grid := fun s => if s = a.slot then some b else cReent.grid s
        byUuid := fun u => if u = a.uuid then some b else cReent.byUuid u
        allList := b :: (cReent.allList.filter (fun x => x.slot != a.slot && x.uuid != a.uuid))
        occupancy := fun s => if s = a.slot then true else cReent.occupancy s
        removing := cReent.removing
      })
    let after := serverRemoveSubLevel c a.slot true entityHook
    (beginRemove ((beginRemove c a).2) a).1 = false ∧
      after.grid a.slot = some b ∧
      after.byUuid a.uuid = some b ∧
      b ∈ after.allList ∧
      a ∉ after.allList ∧
      Consistent after := by
  intro entityHook after
  have hReentBlocked : (beginRemove ((beginRemove c a).2) a).1 = false := by
    simp [beginRemove, haNotRem]
  have hAfterEq : after = finalizeRemove {
      grid := fun s => if s = a.slot then some b else c.grid s
      byUuid := fun u => if u = a.uuid then some b else c.byUuid u
      allList := b :: (c.allList.filter (fun x => x.slot != a.slot && x.uuid != a.uuid))
      occupancy := fun s => if s = a.slot then true else c.occupancy s
      removing := a.instId :: c.removing
    } a true true := by
    simp [after, serverRemoveSubLevel, haGrid, beginRemove, haNotRem, entityHook]
  obtain ⟨hg, hbu, hbIn, haOut, _, hConsAfter⟩ :=
    reentrant_remove_and_realloc_preserves_consistency c a b hcons haGrid hdiff hslot huuid
  rw [hAfterEq]
  exact ⟨hReentBlocked, hg, hbu, hbIn, haOut, hConsAfter⟩

end SableBetterTpsVerify.AllocationScope
