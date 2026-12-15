import Proofs.Discv5ShellReceiveMacOSX86SelectArguments
import Std.Tactic.BVDecide

namespace Discv5.ShellReceive.MacOS.X86_64
open X86

def bitsetBase : Ea := { base := some .rax }
def bitsetAccess (b : BitKind) : Instr := ⟨.bit b .d (.mem bitsetBase) (.reg .rcx), 3⟩
def byteAddress (s : Cpu) : Val :=
  bitStringByte s .d bitsetBase .rcx false (s.rip + 3)
def bitIndex (s : Cpu) : Nat := (s.getReg .d .rcx false).toNat % 8

theorem bts_sites : (linkedSites[91]!).2 = bitsetAccess .bts ∧
    (linkedSites[93]!).2 = bitsetAccess .bts ∧ (linkedSites[107]!).2 = bitsetAccess .bt := by decide +kernel

theorem descriptor_shift_by (r : Val) (nonnegative : r.getLsbD 31 = false) (n : Nat) :
    (Value.sext .d (Value.trunc .d r)).sshiftRight n = (Value.trunc .d r).ushiftRight n := by
  have sign : Value.msb .d (Value.trunc .d r) = false := by
    simpa [Value.msb, Value.trunc, Size.signBit, Size.mask] using nonnegative
  have masked : (Value.trunc .d r).msb = false := by
    simp [BitVec.msb_eq_getLsbD_last, Value.trunc, Size.mask]
  have truncation : Value.trunc .d (Value.trunc .d r) = Value.trunc .d r := by
    simp [Value.trunc, BitVec.and_assoc]
  simp only [Value.sext, truncation, sign, Bool.false_eq_true, if_false]
  exact BitVec.sshiftRight_eq_of_msb_false masked

theorem descriptor_shift (r : Val) (nonnegative : r.getLsbD 31 = false) :
    (Value.sext .d (Value.trunc .d r)).sshiftRight 3 = (Value.trunc .d r).ushiftRight 3 :=
  descriptor_shift_by r nonnegative 3

theorem bts_effect (s : Cpu) (live : s.ms = none)
    (granted : canonical (byteAddress s) = true) :
    let out := step (bitsetAccess .bts) s
    out.mem = s.mem.writeSize .b (byteAddress s)
        (Value.trunc .b (s.mem.readSize .b (byteAddress s) ||| (1#64 <<< bitIndex s))) ∧
      out.regs = s.regs ∧ out.rip = s.rip + 3 := by
  change canonical (bitStringByte s .d bitsetBase .rcx false (s.rip + BitVec.ofNat 64 3)) = true at granted
  unfold bitsetAccess bitIndex byteAddress
  have unlocked : bitsetBase.lock = false := rfl
  simp [step, live, Cpu.stopped, unlocked, granted, Cpu.writeMem, Cpu.readMem, Cpu.getReg, Cpu.undefBit,
    Cpu.setFlags, Cpu.setRip]

theorem bt_effect (s : Cpu) (live : s.ms = none)
    (granted : canonical (byteAddress s) = true) :
    let out := step (bitsetAccess .bt) s
    out.mem = s.mem ∧ out.regs = s.regs ∧ out.rip = s.rip + 3 ∧
      out.flags.cf = (s.mem.readSize .b (byteAddress s)).getLsbD (bitIndex s) := by
  change canonical (bitStringByte s .d bitsetBase .rcx false (s.rip + BitVec.ofNat 64 3)) = true at granted
  unfold bitsetAccess
  rw [step_bt_mem_reg .d bitsetBase .rcx false live rfl granted]
  exact ⟨rfl, rfl, rfl, rfl⟩

end Discv5.ShellReceive.MacOS.X86_64
