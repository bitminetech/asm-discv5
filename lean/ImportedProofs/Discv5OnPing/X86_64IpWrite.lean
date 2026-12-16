import ImportedProofs.Discv5OnPing.X86_64Address

namespace Discv5.OnPing.X86_64
open SendMessage (Layout Input Word)
open X86
open Crypto.X86_64 (byteView byteView_read64)
open Discv5.Baseline
open PacketEncode (SameBytes)
open Discv5.NodeAdd.X86_64 (continuation)

open Discv5.NodeAdd.X86_64 (Access)

set_option maxRecDepth 28000
set_option maxHeartbeats 2000000

variable {l : Layout} {i : Input} {r : Request} {code : Address → Prop}
variable {initial s t : Cpu} {auth : MsgFinish.X86_64.Authority}

theorem bytes_effect {xs} (checked : Equal RLPBytes.X86_64.requirements)
    (h : BytesArgs l r s) (grant : Slice l code (mid r) r.ipBytes)
    (entry : RLPBytes.X86_64.Entry (bytesAuthority auth) s)
    (run : RLPBytes.X86_64.Completed s t xs) :
    t.regs.rax = atField l ((mid r) ++ r.ipBytes).length ∧
    Appended l code (mid r) r.ipBytes (byteView s.mem) (byteView t.mem) := by
  have safe := checked.memorySafety (bytesAuthority auth) s t xs entry run
  obtain ⟨bytes,encoded,written,result⟩ := checked.reference (bytesAuthority auth) s t xs entry run
  rw [h.bytes,RLPBytes.ethlib_equivalent _ (by rw [address_length]; split <;> decide)] at encoded
  have eq : r.ipBytes = bytes := Except.ok.inj encoded
  subst bytes
  rw [h.output] at result written
  refine ⟨?_,?_,?_⟩
  · rw [← advance]
    exact result
  · exact read_after_write grant (s := s) written
  · intro q _ _ miss
    exact safe.2 q (by rw [h.output]; exact miss)

end Discv5.OnPing.X86_64
