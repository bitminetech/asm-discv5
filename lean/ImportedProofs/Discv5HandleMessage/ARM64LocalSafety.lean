import ImportedProofs.Discv5HandleMessage.ARM64AllAccess

namespace Discv5.HandleMessage.ARM64
open Arm64 Discv5.Baseline
open Discv5.Bucket.ARM64 (Access continuation add_imm)
open Discv5.Action.ARM64 (move_gpr)

set_option maxRecDepth 38000
set_option maxHeartbeats 1500000

open SendMessage (Layout Word)

variable {l : Layout} {plaintext body : ByteArray} {offset : Nat} {tag : UInt8}
variable {initial s : State}


open Discv5.Bucket.ARM64 (stack)
open SendMessage (Every Within offset_within)
variable {d : SendMessage.Input}

open SendMessage (Covers)
open SendMessage.ARM64 (Fetches)

structure LocalGrants (l : Layout) (initial : State) : Prop where
  stack : (localStack initial).Valid
  fetch : ∀ q, (callerCode initial).Contains q → (fun q => initial.mem.canExec q 1 = true) q
  data : ∀ q, localByte l initial q → (fun q => initial.mem.canRead q 1 = true) q ∧ (fun q => initial.mem.canWrite q 1 = true) q
  apart : ∀ q, (callerCode initial).Contains q → ¬ localByte l initial q
  separate : (localStack initial).Disjoint l.scratch

structure LocalSafety (l : Layout) (initial : State) (ops : List Access) : Prop where
  owned : Every (Allowed l initial) ops
  mapped : ∀ op ∈ ops, Fetches op (fun q => initial.mem.canExec q 1 = true) ∧ Covers (fun q => initial.mem.canRead q 1 = true) op.read ∧ Covers (fun q => initial.mem.canWrite q 1 = true) op.write
  noninterference : ∀ (read write : Word → Prop),
    (∀ q, (callerCode initial).Contains q → ¬write q) →
    (∀ q, localByte l initial q → ¬read q ∧ ¬write q) →
    ∀ op ∈ ops, Fetches op (fun q => ¬write q) ∧ Covers (fun q => ¬write q) op.read ∧
      Covers (fun q => ¬read q ∧ ¬write q) op.write
  text : ∀ op ∈ ops, Covers (fun q => ¬(callerCode initial).Contains q) op.write

theorem local_safety (entry : SaveEntry initial) (v : l.Valid d)
    {m : Arm64.Memory} (input : Incoming l m plaintext offset)
    (grants : LocalGrants l initial) :
    LocalSafety l initial (wrapper initial l offset (reference plaintext.data.toList)) := by
  have all := wrapper_allowed entry v grants.stack input
  refine ⟨all,?_,?_,?_⟩
  · intro op used
    have safe := all.member used
    exact ⟨fun n hn => grants.fetch _ (safe.fetch n hn),
      safe.read.inside.map (fun q h => (grants.data q h).1),
      safe.write.inside.map (fun q h => (grants.data q h).2)⟩
  · intro read write shared exclusive op used
    have safe := all.member used
    exact ⟨fun n hn => shared _ (safe.fetch n hn),
      safe.read.inside.map (fun q h => (exclusive q h).2),
      safe.write.inside.map exclusive⟩
  · intro op used
    exact (all.member used).write.inside.map (fun q h hit => grants.apart q hit h)

end Discv5.HandleMessage.ARM64
