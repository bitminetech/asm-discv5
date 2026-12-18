import Proofs.Discv5ShellOpenX86_64MacOSDomain
import Proofs.Discv5ShellSendX86_64WindowsWords

namespace Discv5.ShellOpen.X86_64.MacOS

open X86 Discv5.Baseline
open Discv5.Action.X86_64 (Access)
open Discv5.Zero.X86_64 (Grants)
open Discv5.ShellSockaddr (UDPEndpoint)
open Discv5.ShellOpen.MacOS
open Discv5.ShellReceive.X86_64.Linux (fetch)
open Discv5.ShellClose.X86_64.MacOS (ripJump)
open Discv5.Bucket.X86_64 (offset_in read_write_word writeN_outside read_word_unchanged)

set_option maxRecDepth 5000
set_option maxHeartbeats 1500000

variable [host : Host] {g : Grants} {ep : UDPEndpoint} {s t u z : Cpu} {v : Surface} {c : Exchange}
  {flags : Clobbers} {i : Slot} {n : Nat} {log : List Receipt} {op : Operation}

open Discv5.ShellSend.X86_64.Windows (lowWord_mask)

def tested (t : Cpu) : Cpu :=
  {t with
    flags := Flags.logic .d (Value.trunc .d ((t.getReg .d .rax) &&& (t.getReg .d .rax)))
      (t.oracle.bits t.oracle.cursor) t.flags
    oracle := {t.oracle with cursor := t.oracle.cursor + 1}
    rip := t.rip + 2}

omit host in
theorem sign (t : Cpu) : Cc.s.eval (tested t).flags = (t.regs.rax.truncate 32).getLsbD 31 := by
  simp [tested, Cc.eval, Cpu.getReg, Regs.get, Flags.logic, Flags.fromResult, Value.trunc,
    Size.mask, lowWord_mask, Value.msb, show Size.d.signBit = 31 by rfl]

theorem Path.test (p : Path ep s c flags t v i n log) (e : Entry g ep s) (j : Slot)
    (meaning : instruction i = ⟨.bin .test .d (.reg .rax) (.reg .rax), 2⟩ := by rfl)
    (offset : offsets[i.val]! + 2 = offsets[j.val]! := by rfl)
    (width : widths[i.val]! = 2 := by rfl)
    (rd : (layout ep s).read i.val = none := by rfl)
    (wr : (layout ep s).write i.val = none := by rfl)
    (user : regular i.val = true := by rfl)
    (succ : next (layout ep s) c.replies i.val = j.val := by rfl) :
    Path ep s c flags (tested t) v j (n + 1) log := by
  refine p.plain e j _ meaning ?_ p.work.live rfl rfl rfl rfl rfl (p.stride j 2 offset)
    (by rw [width]; rfl) rd wr user succ
  simp [tested, step, wellFormed2, Operand.isMem, Cpu.stopped, p.work.live, Cpu.getReg,
    Cpu.setFlags, Cpu.setRip, Cpu.readOperand, Regs.get, Cpu.undefBit, Oracle.draw]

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

omit host in
theorem descriptorArg (t : Cpu) (live : t.ms = none) :
    step ⟨.mov .d (.reg .rdi) (.reg .r13), 3⟩ t =
      moved t .rdi ((t.regs.r13.truncate 32).zeroExtend 64) 3 := by
  simp [step, Cpu.stopped, live, wellFormed2, Operand.isMem, Cpu.writeOperand, Cpu.readOperand,
    Cpu.getReg, Regs.get, moved, Cpu.setReg, Value.writeView, Value.trunc, Size.mask,
    lowWord_mask]

omit host in
theorem extendFD (t : Cpu) (live : t.ms = none) (pos : (t.regs.rax.truncate 32).msb = false) :
    step ⟨.movx .sign .q .d .r13 (.reg .rax), 3⟩ t =
      moved t .r13 ((t.regs.rax.truncate 32).signExtend 64) 3 := by
  rw [BitVec.signExtend_eq_setWidth_of_msb_false pos]
  have clear : t.regs.rax[31] = false := by simpa [BitVec.msb] using pos
  simp [step, Cpu.stopped, live, Cpu.readOperand, Cpu.getReg, Regs.get, moved, Cpu.setReg,
    Value.writeView, Value.trunc, Size.mask, lowWord_mask, Value.sext, Value.msb,
    show Size.d.signBit = 31 by rfl, clear]

end Discv5.ShellOpen.X86_64.MacOS
