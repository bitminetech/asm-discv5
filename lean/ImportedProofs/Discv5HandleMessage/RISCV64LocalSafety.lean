import ImportedProofs.Discv5HandleMessage.RISCV64AllAccess

namespace Discv5.HandleMessage.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM Discv5.RISCV64.LinkedFetch
open Discv5.LogDistance.RISCV64 (Machine Site Encoding link)
open Discv5.Bucket.RISCV64 (Placement view stack stackPointer savedGpr Stable Access observe Frame)
open Discv5.NodeAdd.RISCV64 (Kept volatile branchState)
open Discv5.SetEndpoint.RISCV64 (decodeGPR branchTaken)
open Discv5.Bucket.RISCV64 (advanceData)

set_option maxRecDepth 38000
set_option maxHeartbeats 1500000

open SendMessage (Layout Word)
open PacketEncode.RISCV64 (ramView view_word)

variable {l : Layout} {plaintext body : ByteArray} {offset : Nat} {tag : UInt8}
variable {p : Placement} {base stop : Address} {s : Machine}


variable {initial : Machine}
open SendMessage (Every Within offset_within)
variable {d : SendMessage.Input}

open SendMessage (Covers)
open SendMessage.RISCV64 (Fetches)

structure LocalGrants (p : Placement) (base : Address) (l : Layout) (initial : Machine) : Prop where
  stack : (localStack initial).Valid
  fetch : ∀ q, (callerCode base).Contains q → p.executable q
  data : ∀ q, localByte l initial q → p.readable q ∧ p.writable q
  apart : ∀ q, (callerCode base).Contains q → ¬ localByte l initial q
  separate : (localStack initial).Disjoint l.scratch

structure LocalSafety (p : Placement) (base : Address) (l : Layout) (initial : Machine) (ops : List Access) : Prop where
  owned : Every (Allowed l base initial) ops
  mapped : ∀ op ∈ ops, Fetches op p.executable ∧ Covers p.readable op.read ∧ Covers p.writable op.write
  noninterference : ∀ (read write : Word → Prop),
    (∀ q, (callerCode base).Contains q → ¬write q) →
    (∀ q, localByte l initial q → ¬read q ∧ ¬write q) →
    ∀ op ∈ ops, Fetches op (fun q => ¬write q) ∧ Covers (fun q => ¬write q) op.read ∧
      Covers (fun q => ¬read q ∧ ¬write q) op.write
  text : ∀ op ∈ ops, Covers (fun q => ¬(callerCode base).Contains q) op.write

theorem local_safety (entry : SaveEntry p initial base) (v : l.Valid d)
    {m : Arm64.Memory} (input : Incoming l m plaintext offset)
    (grants : LocalGrants p base l initial) :
    LocalSafety p base l initial (wrapper base initial l offset (reference plaintext.data.toList)) := by
  have all := wrapper_allowed entry v grants.stack input
  refine ⟨all,?_,?_,?_⟩
  · intro op used
    have safe := all.member used
    exact ⟨fun g h n hn => grants.fetch _ (safe.fetch g h n hn),
      safe.read.inside.map (fun q h => (grants.data q h).1),
      safe.write.inside.map (fun q h => (grants.data q h).2)⟩
  · intro read write shared exclusive op used
    have safe := all.member used
    exact ⟨fun g h n hn => shared _ (safe.fetch g h n hn),
      safe.read.inside.map (fun q h => (exclusive q h).2),
      safe.write.inside.map exclusive⟩
  · intro op used
    exact (all.member used).write.inside.map (fun q h hit => grants.apart q hit h)

end Discv5.HandleMessage.RISCV64
