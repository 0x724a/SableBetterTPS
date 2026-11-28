import Lean
import SableBetterTpsVerify.AllocationScope
import SableBetterTpsVerify.TwoPhaseStorage
import SableBetterTpsVerify.ChunkStatusAndTracking
import SableBetterTpsVerify.PhysicsTicketDelta
import SableBetterTpsVerify.VoxelMaterialDedup
import SableBetterTpsVerify.EntityCollisionPrune
import SableBetterTpsVerify.TrackingSinglePass
import SableBetterTpsVerify.SourcePin

namespace SableBetterTpsVerify.AxiomGuard

open Lean Elab Command

def allowedAxioms : List Name :=
  [``propext, ``Classical.choice, ``Quot.sound]

run_cmd do
  let env ← getEnv
  let names := env.constants.fold (init := #[]) fun acc declName ci =>
    match ci with
    | .thmInfo _ | .defnInfo _ | .axiomInfo _ | .opaqueInfo _ =>
      if (`SableBetterTpsVerify).isPrefixOf declName then acc.push declName else acc
    | _ => acc
  if names.isEmpty then
    throwError "AxiomGuard found no declarations under SableBetterTpsVerify"
  for declName in names do
    match env.find? declName with
    | some (.axiomInfo _) =>
      throwError "Custom axiom `{declName}` is forbidden"
    | some (.opaqueInfo _) =>
      throwError "Opaque declaration `{declName}` is forbidden"
    | _ => pure ()
    let axioms ← Lean.collectAxioms declName
    for ax in axioms do
      unless allowedAxioms.contains ax do
        throwError "Disallowed axiom `{ax}` in transitive closure of `{declName}`"

end SableBetterTpsVerify.AxiomGuard
