import Proofs.Discv5DeriveKeysARM64Access
import Proofs.Discv5DeriveKeysOutcome

namespace Discv5.DeriveKeys.ARM64

open Arm64 (State)
open Crypto.ARM64.Imported (runDecoded)
open Crypto.HMACSHA256.ARM64 (savedRegister)
variable {s t : State}

structure ReadyToLeave (s t : State) : Prop where
  pc : t.pc = s.pc + 336#64
  stack : t.sp = frameSP s
  spills : Saved s t.mem
  outcome : Outcome (buffers s) (Discv5.DeriveKeys.ARM64.stack s) s.mem t.mem (t.readReg64 .x0)
  live : t.status = .Running

structure Completed (s t : State) : Prop where
  pc : t.pc = s.readReg64 .lr
  stack : t.sp = s.sp
  registers : ∀ i : Fin 12, t.readReg64 (savedRegister i.val) = s.readReg64 (savedRegister i.val)
  live : t.status = .Running
  outcome : Outcome (buffers s) (Discv5.DeriveKeys.ARM64.stack s) s.mem t.mem (t.readReg64 .x0)

theorem ReadyToLeave.finish {layout : LinkLayout} (h : ReadyToLeave s t)
    (entry : Layout s) (g : Grants layout s) (kept : Forward s.mem t.mem) :
    Completed s (runDecoded leave t) := by
  obtain ⟨sp, pc, regs, code, mem, live⟩ :=
    restore_abi h.stack h.spills (g.exit entry h.stack kept)
  refine ⟨pc, sp, regs, live.trans h.live, ?_⟩
  rw [code, mem]
  exact h.outcome

theorem Resumed.rejected (e : Resumed s t) (bad : ecdhStatus (inputs s) ≠ 0) :
    ReadyToLeave s (statusRoute t) := by
  have no := e.payload
  rw [if_neg bad] at no
  have reject := mt e.accepted.mp bad
  refine ⟨?_, e.stack, e.spills, Outcome.rejected no ?_ e.outside, e.live⟩
  · change (if t.readReg64 .x0 = 0 then t.pc + 12#64 else t.pc + 244#64) = _
    rw [if_neg reject, e.pc, BitVec.add_assoc]
    rfl
  · simp (config := {decide := true}) [statusRoute, afterTest, Arm64.State.readReg64,
      Arm64.State.writeReg64, Arm64.State.setPC, Arm64.RegFile.read, Arm64.RegFile.write]

end Discv5.DeriveKeys.ARM64
