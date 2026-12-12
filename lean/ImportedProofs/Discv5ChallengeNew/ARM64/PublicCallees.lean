import ImportedProofs.Discv5ChallengeNew.ARM64.PublicInputs

namespace Discv5.ChallengeNew.ARM64

open Arm64 Crypto.ARM64.Imported
open Crypto.Baseline (AccessEvent)

structure PublicTrace where
  instructions : List Word
  accesses : List AccessEvent

def publicTrace (events : List InstructionObservation) : PublicTrace :=
  ⟨events.map InstructionObservation.pc, events.map observedAccessEvent⟩

def PublicTrace.append (a b : PublicTrace) : PublicTrace :=
  ⟨a.instructions ++ b.instructions, a.accesses ++ b.accesses⟩

theorem publicTrace_append (a b : List InstructionObservation) :
    publicTrace (a ++ b) = (publicTrace a).append (publicTrace b) := by
  simp [publicTrace, PublicTrace.append, List.map_append]

theorem copy_public {s t v w : State} {left right : List Copy.ARM64.Observation}
    (a : Copy.ARM64.Entry s) (b : Copy.ARM64.Entry t)
    (same : Copy.ARM64.PublicEq s t)
    (l : Copy.ARM64.Completed s v left) (r : Copy.ARM64.Completed t w right)
    {before after : List InstructionObservation}
    (beforePC : before.map InstructionObservation.pc = left.map Copy.ARM64.Observation.pc)
    (afterPC : after.map InstructionObservation.pc = right.map Copy.ARM64.Observation.pc)
    (beforeAccess : before.map observedAccessEvent = left.map copyAccess)
    (afterAccess : after.map observedAccessEvent = right.map copyAccess) :
    publicTrace before = publicTrace after := by
  have observed := (_root_.ARM64.discv5_copy.equal.publicTrace _ _ _ _ _ _ a b same l r).1
  simp only [publicTrace, beforePC, beforeAccess, afterPC, afterAccess, observed]

theorem random_public {base sha copy : Word} {calls : Random.ARM64.BranchWords}
    {s t v w : State} {left right : List InstructionObservation}
    (a : Random.ARM64.Entry base sha copy calls s)
    (b : Random.ARM64.Entry base sha copy calls t) (same : Random.ARM64.PublicInputs s t)
    (l : Random.ARM64.Completed base sha copy calls s v left)
    (r : Random.ARM64.Completed base sha copy calls t w right) :
    publicTrace left = publicTrace right :=
  congrArg publicTrace
    (_root_.ARM64.discv5_random.equal.publicTrace _ _ _ _ _ _ _ _ _ _ a b same l r).1

theorem find_public {s t v w : State} {left right : List NodeFind.ARM64.Access}
    (a : NodeFind.ARM64.Entry s) (b : NodeFind.ARM64.Entry t)
    (same : NodeFind.ARM64.PublicEq s t)
    (l : NodeFind.ARM64.Completed s v left) (r : NodeFind.ARM64.Completed t w right)
    {before after : List InstructionObservation}
    (beforePC : before.map InstructionObservation.pc = left.map Bucket.ARM64.Access.pc)
    (afterPC : after.map InstructionObservation.pc = right.map Bucket.ARM64.Access.pc)
    (beforeAccess : before.map observedAccessEvent = left.map findAccess)
    (afterAccess : after.map observedAccessEvent = right.map findAccess) :
    publicTrace before = publicTrace after := by
  have observed := (_root_.ARM64.discv5_node_find.equal.publicTrace _ _ _ _ _ _ a b same l r).1
  simp only [publicTrace, beforePC, beforeAccess, afterPC, afterAccess, observed]

theorem store_public {base : Word} {s t v w : State} {k m : Nat}
    {left right : List StoreBE.ARM64.Observation}
    (a : StoreBE.ARM64.Entry base s) (b : StoreBE.ARM64.Entry base t)
    (same : StoreBE.ARM64.SamePublic s t)
    (l : StoreBE.ARM64.Call base s v k left) (r : StoreBE.ARM64.Call base t w m right)
    {before after : List InstructionObservation}
    (beforePC : before.map InstructionObservation.pc = left.map StoreBE.ARM64.Observation.fetch)
    (afterPC : after.map InstructionObservation.pc = right.map StoreBE.ARM64.Observation.fetch)
    (beforeAccess : before.map observedAccessEvent = left.map storeAccess)
    (afterAccess : after.map observedAccessEvent = right.map storeAccess) :
    publicTrace before = publicTrace after := by
  have observed := (_root_.ARM64.discv5_store_be.equal.publicTrace _ _ _ _ _ _ _ _ _ a b same l r).2.1
  simp only [publicTrace, beforePC, beforeAccess, afterPC, afterAccess, observed]

end Discv5.ChallengeNew.ARM64
