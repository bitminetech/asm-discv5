import ImportedProofs.Discv5NodesSend.X86_64Word

namespace Discv5.NodesSend.X86_64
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

theorem scalar_effect {a : Id} {value : Word} {xs} (checked : Equal RLPUInt.X86_64.requirements)
    (h : ScalarArgs l a value s) (grant : Slice l code a (RLPUInt.reference value))
    (entry : RLPUInt.X86_64.Entry (scalarAuthority auth) s)
    (run : RLPUInt.X86_64.Completed s t xs) :
    t.regs.rax = atField l (a ++ (RLPUInt.reference value)).length ∧
    Appended l code a (RLPUInt.reference value) (byteView s.mem) (byteView t.mem) := by
  have safe := checked.memorySafety (scalarAuthority auth) s t xs entry run
  have outcome := checked.reference (scalarAuthority auth) s t xs entry run
  dsimp only at outcome
  rw [h.valueEq,RLPUInt.ethlibReference_eq] at outcome
  obtain ⟨written,result⟩ := outcome
  rw [h.output] at result written
  refine ⟨?_,?_,?_⟩
  · rw [← advance]
    exact result
  · exact read_after_write grant (s := s) written
  · intro q _ _ miss
    exact safe.2 q (by rw [h.output]; exact miss)

end Discv5.NodesSend.X86_64
