import ImportedProofs.Discv5OnPing.ARM64Address

namespace Discv5.OnPing.ARM64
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

theorem bytes_effect {xs} (checked : Equal RLPBytes.ARM64.requirements)
    (h : BytesArgs l r s) (grant : Slice l code (mid r) r.ipBytes)
    (entry : RLPBytes.ARM64.Entry s)
    (run : RLPBytes.ARM64.Completed s t xs) :
    t.readReg64 .x0 = atField l ((mid r) ++ r.ipBytes).length ∧
    Appended l code (mid r) r.ipBytes s.mem t.mem := by
  have safe := checked.memorySafety s t xs entry run
  obtain ⟨bytes,encoded,written,result⟩ := checked.reference s t xs entry run
  rw [h.bytes,RLPBytes.ethlib_equivalent _ (by rw [address_length]; split <;> decide)] at encoded
  have eq : r.ipBytes = bytes := Except.ok.inj encoded
  subst bytes
  rw [h.output] at result written
  refine ⟨?_,?_,?_⟩
  · rw [← advance]
    exact result
  · exact read_after_write grant (s := s) written
  · intro q _ _ miss
    apply Crypto.ARM64.Imported.read8_of_cell
    exact safe.2 q (by rw [h.output]; exact miss)

end Discv5.OnPing.ARM64
