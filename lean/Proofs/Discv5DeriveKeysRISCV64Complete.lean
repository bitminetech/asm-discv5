import Proofs.Discv5DeriveKeysRISCV64Stage

namespace Discv5.DeriveKeys.RISCV64

open Crypto.RISCV64 (CPU reg_put reg_advance)
open Crypto.ARM64.Imported (caller_region_contains_offset caller_outside_delta)
open AES128GHASH.RV64 (octets)

variable {s t u : CPU} {layout : LinkLayout}

theorem Published.spills (done : Published t u) (h : Active s t) (valid : Layout s) :
    Saved s u.mem := by
  apply h.spills.keep
  rw [done.memory, h.destination]
  intro k _ right
  apply publish_outside
  apply caller_outside_delta _ valid.buffersValid.keys
  intro hit
  apply valid.buffersValid.distinct _ ⟨?_, hit⟩
  have inside := caller_region_contains_offset _ valid.valid (1392 + k)
    (by change 1392 + k < 2256; omega)
  rw [BitVec.ofNat_add, ← BitVec.add_assoc,
    show (Discv5.DeriveKeys.RISCV64.stack s).base + BitVec.ofNat 64 1392 = frameSP s by
      change frameSP s - 1392#64 + 1392#64 = _; bv_omega] at inside
  exact inside

theorem Published.outcome (done : Published t u) (h : Active s t) (valid : Layout s)
    {secret : ByteArray} (answer : (reference (inputs s)).map encode = some (material (inputs s) secret))
    (data : octets t.mem (workspace s + 720#64) 32 = (material (inputs s) secret).data.toList) :
    Outcome (buffers s) (Discv5.DeriveKeys.RISCV64.stack s) s.mem u.mem (u.reg 10) := by
  rw [done.memory, h.destination, h.work_eq]
  exact Outcome.published valid.buffersValid answer done.code data h.outside

set_option maxRecDepth 12000 in
theorem publish_platform (t : CPU) :
    (afterPublish t).reg 3 = t.reg 3 ∧ (afterPublish t).reg 4 = t.reg 4 := by
  simp (config := {decide := true}) [afterPublish, publishCode, Crypto.RISCV64.Instruction.step,
    CPU.advance, CPU.put, CPU.reg, CPU.write]

def written (t : CPU) := afterPublish t

def successTail (t : CPU) := jumpSuccess.step (written t)

theorem Published.exit (done : Published t u) (h : Active s t) (valid : Layout s)
    (pc : t.pc = s.pc + 264#64) (gp : u.reg 3 = t.reg 3) (tp : u.reg 4 = t.reg 4)
    (result : Outcome (buffers s) (Discv5.DeriveKeys.RISCV64.stack s) s.mem u.mem (u.reg 10)) :
    ReadyToLeave s (jumpSuccess.step u) := by
  rw [jump_effect]
  refine ⟨?_, done.stack.trans h.stack, done.spills h valid, result, gp.trans h.gp, tp.trans h.tp⟩
  change u.pc + 4#64 = _
  rw [done.pc, pc, BitVec.add_assoc, BitVec.add_assoc]
  rfl

theorem Active.complete (h : Active s t) (initial : Admitted layout s)
    (pc : t.pc = s.pc + 264#64)
    {secret : ByteArray} (answer : (reference (inputs s)).map encode = some (material (inputs s) secret))
    (data : octets t.mem (workspace s + 720#64) 32 = (material (inputs s) secret).data.toList) :
    Published t (written t) ∧ ReadyToLeave s (successTail t) ∧
      Completed s (exitState (successTail t)) := by
  have away : OutputAway (work t) (t.reg 21) := by
    rw [h.work_eq, h.destination]
    exact initial.geometry.outputAway
  have done : Published t (written t) := publish_effect t away
  have out := done.outcome h initial.geometry answer data
  have ready := done.exit h initial.geometry pc (publish_platform t).1 (publish_platform t).2 out
  exact ⟨done, ready, ready.finish initial.link⟩

end Discv5.DeriveKeys.RISCV64
