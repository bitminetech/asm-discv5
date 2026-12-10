import Proofs.Discv5SessionPutARM64FullFrame
namespace Discv5.SessionPut.ARM64
open Arm64 Discv5.Baseline

theorem result_frame (s t w z : State) (child : Address → Prop)
    (slot : w.readReg64 (.gpr 23) = t.readReg64 (.gpr 23))
    (lastFrame : ∀ a, ¬Discv5.Zero.ARM64.Within (Discv5.Bucket.ARM64.stack s).base 96 a → child a →
      ¬Discv5.Copy.ARM64.Within (t.readReg64 (.gpr 23)) 64 a → w.mem.cells a = s.mem.cells a)
    (mem : z.mem = finalWriteMem w) :
    ∀ a, ¬Discv5.Zero.ARM64.Within (Discv5.Bucket.ARM64.stack s).base 96 a → child a →
      ¬Discv5.Zero.ARM64.Within (t.readReg64 (.gpr 23)) 112 a → z.mem.cells a = s.mem.cells a := by
  intro a outer hc outside
  have out64 : ¬Discv5.Copy.ARM64.Within (t.readReg64 (.gpr 23)) 64 a := by
    intro h
    obtain ⟨i,hi,eq⟩ := h
    apply outside
    exact ⟨i,by omega,eq⟩
  rw [mem,slot_write_frame w a (by rw [slot]; exact outside),lastFrame a outer hc out64]
end Discv5.SessionPut.ARM64
