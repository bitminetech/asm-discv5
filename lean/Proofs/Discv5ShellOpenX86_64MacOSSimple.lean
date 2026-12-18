import Proofs.Discv5ShellOpenX86_64MacOSStore

namespace Discv5.ShellOpen.X86_64.MacOS

open X86 Discv5.Baseline

variable [host : Host]
open Discv5.Action.X86_64 (Access)
open Discv5.Zero.X86_64 (Grants)
open Discv5.ShellSockaddr (UDPEndpoint)
open Discv5.ShellOpen.MacOS

variable {g : Grants} {ep : UDPEndpoint} {s t u z : Cpu} {v : Surface} {c : Exchange}
  {flags : Clobbers} {i : Slot} {n : Nat} {log : List Receipt}

open Discv5.ShellReceive.X86_64.Linux (load lea)

def moved (t : Cpu) (dst : GPR) (x : Val) (len : Nat) : Cpu :=
  (t.setReg .q dst x).setRip (t.rip + BitVec.ofNat 64 len)

theorem Path.stride (p : Path ep s c flags t v i n log) (j : Slot) (len : Nat)
    (offset : offsets[i.val]! + len = offsets[j.val]!) :
    t.rip + BitVec.ofNat 64 len = pcAt s.rip j := by
  rw [p.pc, pcAt, BitVec.add_assoc, ← BitVec.ofNat_add, offset]
  rfl

theorem Path.move (p : Path ep s c flags t v i n log) (e : Entry g ep s)
    (j : Slot) (op : Op) (len : Nat) (dst : GPR) (x : Val)
    (meaning : instruction i = ⟨op, len⟩)
    (exec : step ⟨op, len⟩ t = moved t dst x len)
    (offset : offsets[i.val]! + len = offsets[j.val]! := by rfl)
    (obs : observe t ⟨op, len⟩ = ⟨t.rip, widths[i.val]!, none, none⟩ := by rfl)
    (sp : (moved t dst x len).regs.rsp = t.regs.rsp := by rfl)
    (src : (moved t dst x len).regs.rbx = t.regs.rbx := by rfl)
    (ctx : (moved t dst x len).regs.rbp = t.regs.rbp := by rfl)
    (evt : (moved t dst x len).regs.r12 = t.regs.r12 := by rfl)
    (rd : (layout ep s).read i.val = none := by rfl)
    (wr : (layout ep s).write i.val = none := by rfl)
    (user : regular i.val = true := by rfl)
    (succ : next (layout ep s) c.replies i.val = j.val := by rfl) :
    Path ep s c flags (moved t dst x len) v j (n + 1) log :=
  p.plain e j _ meaning exec p.work.live sp src ctx evt rfl (p.stride j len offset) obs rd wr user succ

omit host in
theorem moveImmediate (t : Cpu) (live : t.ms = none) (dst : GPR) (x : Val) (len : Nat)
    (small : Value.trunc .d (Value.trunc .d x) = x) :
    step ⟨.mov .d (.reg dst) (.imm x), len⟩ t = moved t dst x len := by
  simp [step, Cpu.stopped, live, wellFormed2, Operand.isMem, Cpu.writeOperand, Cpu.readOperand,
    moved, Cpu.setReg, Value.writeView, small]

omit host in
theorem moveRegister (t : Cpu) (live : t.ms = none) (dst src : GPR) (len : Nat) :
    step ⟨.mov .q (.reg dst) (.reg src), len⟩ t = moved t dst (t.regs.get src) len := by
  simp [step, Cpu.stopped, live, wellFormed2, Operand.isMem, Cpu.writeOperand, Cpu.readOperand,
    Cpu.getReg, moved, Value.trunc, Size.mask]
  rw [show 18446744073709551615#64 = BitVec.allOnes 64 from rfl, BitVec.and_allOnes]

omit host in
theorem moveAddress (t : Cpu) (live : t.ms = none) (dst src : GPR) (off : Val) (len : Nat) :
    step ⟨lea dst src off, len⟩ t = moved t dst (t.regs.get src + off) len := by
  simp [step, Cpu.stopped, live, moved, lea, Ea.offset]

end Discv5.ShellOpen.X86_64.MacOS
