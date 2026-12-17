import ImportedProofs.Discv5LookupAdvance.ARM64Pack
namespace Discv5.LookupAdvance.ARM64
open RequestDispatch
open Reply (upper)
open NodesSend (level nested)
open CandidateInsert (Candidate)
open RequestDispatch.ARM64
open SendMessage (Layout)
open Arm64
open Discv5.Baseline
open PacketEncode.ARM64 (fixedRegs)

open Discv5.Bucket.ARM64 (continuation)

open Discv5.Bucket.ARM64 (pushed stack Access setupTrace savedBytes saved_length)

set_option maxRecDepth 32000
set_option maxHeartbeats 3000000

variable {l : Layout} {i : Input} {peers : Peers} {d : SendMessage.Input} {code : Address → Prop}
variable {initial s t : State}
variable {j : Fin 16} {cand : Candidate} {progress : Progress}

open PacketEncode (SameBytes)
open Discv5.Bucket.ARM64 (stack slot offset_in read_from_byte_grants continuation)
open Discv5.NodeFind.ARM64 (keptMachine)

theorem restore_frame (entry : SaveEntry initial)
    (area : outer l = ⟨(stack initial).base,96⟩)
    (loaded : ImageLoaded initial.pc s.mem)
    (same : SameBytes (spilled initial) s.mem (outer l))
    (read : ∀ a, (stack initial).Contains a → s.mem.canRead a 1 = true) :
    SavedFrame initial s.mem := by
  rw [area] at same
  refine ⟨loaded,fun k hk => same.word (8*k) (by change 8*k+8 ≤ 96; omega),?_⟩
  intro k hk
  apply read_from_byte_grants
  intro j hj
  apply read
  rw [Discv5.Bucket.ARM64.slot,BitVec.add_assoc,← BitVec.ofNat_add]
  exact offset_in (stack_valid entry) (by change 8*k+j < 96; omega)

end Discv5.LookupAdvance.ARM64
