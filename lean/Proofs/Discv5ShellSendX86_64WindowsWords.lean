import Proofs.Discv5ShellSendX86_64LinuxPeerMemory
import Models.Discv5ShellNowX86_64Windows

namespace Discv5.ShellSend.X86_64.Windows
open X86
open Discv5.ShellSend.X86_64.Linux (patchMemory patch_writeN)

/-- Word and home-area rules shared by Winsock calls. They need no receive callee contracts. -/
theorem lowWord_mask (x : Val) :
    x &&& 4294967295#64 = (x.truncate 32).zeroExtend 64 := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_and, BitVec.toNat_setWidth_of_le (by decide : 32 ≤ 64)]
  exact Nat.and_two_pow_sub_one_eq_mod x.toNat 32

def compareFailure : Instr := ⟨.bin .cmp .d (.reg .rax) (.imm (-1)), 3⟩

theorem cmp_failure (s : Cpu) (live : s.ms = none) :
    step compareFailure s = {s with
      flags := Flags.sub .d (s.getReg .d .rax) (Value.trunc .d (-1)) s.flags
      rip := s.rip + 3} := by
  simp [compareFailure, step, wellFormed2, Operand.isMem, Cpu.stopped, live, Cpu.getReg,
    Cpu.setFlags, Cpu.setRip, Cpu.readOperand, Regs.get]

theorem failure_taken (word : Val) (flags : Flags) :
    Cc.e.eval (Flags.sub .d (Value.trunc .d word) (Value.trunc .d (-1)) flags) = (word.truncate 32 == -1) := by
  simp [Cc.eval, Flags.sub, Flags.subResult, Flags.fromResult, Value.isZero,
    Value.trunc, Size.mask]
  apply Bool.eq_iff_iff.mpr
  simp only [beq_iff_eq, BitVec.sub_eq_add_neg]
  rw [BitVec.and_assoc, BitVec.and_self, lowWord_mask ((word &&& 4294967295#64) + -4294967295#64)]
  change (BitVec.setWidth 32 ((word &&& 4294967295#64) + -4294967295#64)).zeroExtend 64 = 0#64 ↔
    word.truncate 32 = 4294967295#32
  rw [BitVec.setWidth_add _ _ (by decide), lowWord_mask word]
  simp only [BitVec.zeroExtend, BitVec.setWidth_setWidth_of_le _ (by decide : 32 ≤ 64), BitVec.setWidth_eq]
  change ((word.truncate 32) + 1#32).zeroExtend 64 = 0#64 ↔ word.truncate 32 = 4294967295#32
  constructor
  · intro eq
    have eq32 := congrArg (BitVec.setWidth 32) eq
    simp only [BitVec.zeroExtend, BitVec.setWidth_setWidth_of_le _ (by decide : 32 ≤ 64),
      BitVec.setWidth_eq] at eq32
    have shifted := congrArg (· - 1#32) eq32
    change word.truncate 32 + 1#32 - 1#32 = 4294967295#32 at shifted
    rw [BitVec.add_sub_cancel] at shifted
    exact shifted
  · intro eq
    rw [eq]
    rfl

private theorem patch_write_byte (m : Mem) (a p : Val) (b v : BitVec 8) (away : a ≠ p) :
    (patchMemory m a b).write p v = patchMemory (m.write p v) a b := by
  have h := patch_writeN m a p (v.zeroExtend 64) b 1 (by
    intro i fit
    have zero : i = 0 := by omega
    simpa [zero] using away)
  simpa [Mem.writeN] using h

theorem writeHome_peer {m : Mem} {address rsp : Val} {byte : BitVec 8} (c : Discv5.ShellNow.X86_64.Windows.Completion)
    (away : ∀ i < 32, address ≠ rsp + 8 + BitVec.ofNat 64 i) :
    c.writeHome rsp (patchMemory m address byte) =
      patchMemory (c.writeHome rsp m) address byte := by
  unfold Discv5.ShellNow.X86_64.Windows.Completion.writeHome
  induction c.homeWrites generalizing m with
  | nil => rfl
  | cons x more ih =>
      obtain ⟨i, value⟩ := x
      simp only [List.foldl_cons]
      rw [patch_write_byte _ _ _ _ _ (away _ i.isLt)]
      exact ih

end Discv5.ShellSend.X86_64.Windows
