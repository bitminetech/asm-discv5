import ImportedProofs.Discv5NodesSend.ARM64Word

namespace Discv5.NodesSend.ARM64
open SendMessage (Layout Input Word)
open Arm64
open Discv5.Baseline
open PacketEncode (SameBytes)
open Discv5.Bucket.ARM64 (continuation)

open Discv5.Bucket.ARM64 (pushed stack Access setupTrace savedBytes saved_length)

set_option maxRecDepth 28000
set_option maxHeartbeats 2000000

variable {l : Layout} {i : Input} {r : Request} {code : Address → Prop}
variable {initial s t : State}

theorem scalar_effect {a : Id} {value : Word} {xs} (checked : Equal RLPUInt.ARM64.requirements)
    (h : ScalarArgs l a value s) (grant : Slice l code a (RLPUInt.reference value))
    (entry : RLPUInt.ARM64.Entry s)
    (run : RLPUInt.ARM64.Completed s t xs) :
    t.readReg64 .x0 = atField l (a ++ (RLPUInt.reference value)).length ∧
    Appended l code a (RLPUInt.reference value) s.mem t.mem := by
  have safe := checked.memorySafety s t xs entry run
  have outcome := checked.reference s t xs entry run
  dsimp only at outcome
  rw [h.valueEq,RLPUInt.ethlibReference_eq] at outcome
  obtain ⟨written,result⟩ := outcome
  rw [h.output] at result written
  refine ⟨?_,?_,?_⟩
  · rw [← advance]
    exact result
  · exact read_after_write grant (s := s) written
  · intro q _ _ miss
    apply Crypto.ARM64.Imported.read8_of_cell
    exact safe.2 q (by rw [h.output]; exact miss)

end Discv5.NodesSend.ARM64
