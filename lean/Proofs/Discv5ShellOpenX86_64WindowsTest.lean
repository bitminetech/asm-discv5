import Proofs.Discv5ShellSendX86_64WindowsWords
import Proofs.Discv5ShellOpenX86_64WindowsInvoke

namespace Discv5.ShellOpen.X86_64.Windows

open X86 Discv5.Baseline
open Discv5.Action.X86_64 (Access)
open Discv5.Zero.X86_64 (Grants)
open Discv5.ShellSockaddr (UDPEndpoint)
open Discv5.ShellOpen.Windows

variable {g : Grants} {ep : UDPEndpoint} {s t u z : Cpu} {v : Surface} {c : Exchange}
  {flags : Clobbers} {i : Slot} {n : Nat} {log : List Receipt}

open Discv5.ShellOpen.Linux (allocated)

open Discv5.ShellSend.X86_64.Windows (lowWord_mask)
variable {old : Option UInt32}

def tested (t : Cpu) : Cpu :=
  {t with
    flags := Flags.logic .d (Value.trunc .d ((t.getReg .d .rax) &&& (t.getReg .d .rax)))
      (t.oracle.bits t.oracle.cursor) t.flags
    oracle := {t.oracle with cursor := t.oracle.cursor + 1}
    rip := t.rip + 2}

theorem test_low (t : Cpu) : (tested t).flags.zf = (t.regs.rax.truncate 32 == 0) := by
  simp [tested, Cpu.getReg, Regs.get, Flags.logic, Flags.fromResult, Value.isZero,
    Value.trunc, Size.mask, BitVec.and_assoc]
  rw [lowWord_mask]
  apply Bool.eq_iff_iff.mpr
  simp only [beq_iff_eq]
  constructor
  · intro h
    apply BitVec.eq_of_toNat_eq
    simpa [BitVec.zeroExtend, BitVec.toNat_setWidth_of_le (by decide : 32 ≤ 64)] using
      congrArg BitVec.toNat h
  · intro h
    change (t.regs.rax.truncate 32).zeroExtend 64 = _
    rw [show t.regs.rax.truncate 32 = 0 from h]
    rfl

theorem Path.test (p : Path ep s c flags t v i n log old) (e : Entry g ep s) (j : Slot)
    (meaning : instruction i = ⟨.bin .test .d (.reg .rax) (.reg .rax), 2⟩ := by rfl)
    (offset : offsets[i.val]! + 2 = offsets[j.val]! := by rfl)
    (width : widths[i.val]! = 2 := by rfl)
    (rd : (layout ep s).read i.val = none := by rfl)
    (wr : (layout ep s).write i.val = none := by rfl)
    (user : regular i.val = true := by rfl)
    (succ : next (layout ep s) c.replies i.val = j.val := by rfl) :
    Path ep s c flags (tested t) v j (n + 1) log old := by
  refine p.plain e j _ meaning ?_ p.work.live rfl rfl rfl rfl rfl (p.stride j 2 offset)
    (by rw [width]; rfl) rd wr user succ
  simp [tested, step, wellFormed2, Operand.isMem, Cpu.stopped, p.work.live, Cpu.getReg,
    Cpu.setFlags, Cpu.setRip, Cpu.readOperand, Regs.get, Cpu.undefBit, Oracle.draw]

theorem moveLow (t : Cpu) (live : t.ms = none) (dst : GPR) :
    step ⟨.mov .d (.reg dst) (.reg .rax), 3⟩ t =
      moved t dst ((t.regs.rax.truncate 32).zeroExtend 64) 3 := by
  simp [step, Cpu.stopped, live, wellFormed2, Operand.isMem, Cpu.writeOperand, Cpu.readOperand,
    Cpu.getReg, Regs.get, moved, Cpu.setReg, Value.writeView, Value.trunc, Size.mask,
    lowWord_mask]

theorem Path.jump (p : Path ep s c flags t v i n log) (e : Entry g ep s) (j : Slot) (d len : Nat)
    (meaning : instruction i = ⟨.jmp (.rel (BitVec.ofNat 64 d)), len⟩ := by rfl)
    (offset : offsets[i.val]! + (len + d) = offsets[j.val]! := by rfl)
    (width : widths[i.val]! = len := by rfl)
    (rd : (layout ep s).read i.val = none := by rfl)
    (wr : (layout ep s).write i.val = none := by rfl)
    (user : regular i.val = true := by rfl)
    (succ : next (layout ep s) c.replies i.val = j.val := by rfl) :
    Path ep s c flags (t.setRip (pcAt s.rip j)) v j (n + 1) log := by
  refine p.plain e j _ meaning ?_ p.work.live rfl rfl rfl rfl rfl rfl
    (by rw [width]; rfl) rd wr user succ
  have dest := (e.codeGrant _ (.inl (inText e.codeValid j))).2
  have edge : t.rip + BitVec.ofNat 64 len + BitVec.ofNat 64 d = pcAt s.rip j := by
    rw [BitVec.add_assoc]
    have h := p.stride j (len+d) offset
    rw [BitVec.ofNat_add] at h
    exact h
  simp [step, Cpu.stopped, p.work.live, edge, Cpu.setRipChecked, dest, Cpu.setRip]

end Discv5.ShellOpen.X86_64.Windows
