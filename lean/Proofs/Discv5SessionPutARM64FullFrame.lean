import Proofs.Discv5SessionPutARM64WriteFrame
namespace Discv5.SessionPut.ARM64
open Arm64 Discv5.Baseline

theorem slot_write_frame (s : State) (p : Address)
    (outside : ¬Discv5.Zero.ARM64.Within (s.readReg64 (.gpr 23)) 112 p) :
    (finalWriteMem s).cells p = s.mem.cells p := by
  apply final_write_outside
  intro off member ⟨i,hi,eq⟩
  simp only [List.mem_cons, List.not_mem_nil, or_false] at member
  apply outside
  refine ⟨off+i,?_,?_⟩
  · rcases member with rfl | rfl | rfl | rfl | rfl | rfl <;> omega
  · rw [BitVec.ofNat_add]
    simpa only [BitVec.add_assoc] using eq

theorem final_write_permissions (s : State) (p : Address) : (finalWriteMem s).perm p = s.mem.perm p := by
  unfold finalWriteMem counterMem secondKeyMem firstKeyMem
  repeat rw [Discv5.Bucket.ARM64.write64_bytes,Discv5.Copy.ARM64.writeBytes_perm]
end Discv5.SessionPut.ARM64
