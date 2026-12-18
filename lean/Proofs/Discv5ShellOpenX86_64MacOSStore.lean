import Proofs.Discv5ShellOpenX86_64MacOSPath

namespace Discv5.ShellOpen.X86_64.MacOS

open X86 Discv5.Baseline

variable [host : Host]
open Discv5.Action.X86_64 (Access)
open Discv5.Zero.X86_64 (Grants)
open Discv5.ShellSockaddr (UDPEndpoint)
open Discv5.ShellOpen.MacOS

variable {g : Grants} {ep : UDPEndpoint} {s t u z : Cpu} {v : Surface} {c : Exchange}
  {flags : Clobbers} {i : Slot} {n : Nat} {log : List Receipt}

open Discv5.ShellReceive.X86_64.Linux (store load lea)

def stored (t : Cpu) (addr x : Val) (len : Nat) : Cpu :=
  (t.writeMem .q addr x).setRip (t.rip + BitVec.ofNat 64 len)

theorem Path.storeCell (p : Path ep s c flags t v i n log) (e : Entry g ep s)
    (j : Slot) (k : Cell) (base : GPR) (off : Val) (src : Operand) (len : Nat) (x : Val)
    (meaning : instruction i = ⟨store .q base off src, len⟩)
    (nonmem : src.isMem = false) (unlocked : src.locked = false)
    (value : t.readOperand .q (t.rip + BitVec.ofNat 64 len) src = x)
    (addr : t.regs.get base + off = k.addr s)
    (offset : offsets[i.val]! + len = offsets[j.val]!)
    (width : widths[i.val]! = len)
    (rd : (layout ep s).read i.val = none)
    (wr : (layout ep s).write i.val = some (k.addr s, 8))
    (user : regular i.val = true) (succ : next (layout ep s) c.replies i.val = j.val) :
    Path ep s c flags (stored t (k.addr s) x len) (putCell v k x) j (n + 1) log := by
  refine p.advance e j _ meaning ?_ (p.work.cell (u := stored t (k.addr s) x len) e k x p.work.live rfl rfl) ?_ ?_ ?_ user succ
    (local_write _ _ _ _ (fun _ h => k.localWrite e h))
  · simp [stored, store, Discv5.ShellSend.X86_64.memoryOperand, step, Cpu.stopped, p.work.live,
      wellFormed2, nonmem, unlocked, Cpu.writeOperand, Ea.addr, Ea.offset, addr, value]
  · change t.rip + BitVec.ofNat 64 len = _
    rw [p.pc, pcAt, BitVec.add_assoc, ← BitVec.ofNat_add, offset]; rfl
  · simp [observe, projected, store, Discv5.ShellSend.X86_64.memoryOperand, Ea.addr, Ea.offset,
      addr, width, rd, wr, p.pc, Size.bytes]
    rfl
  · exact AccessWithin.writeOnly rd wr (k.span e)

theorem Path.plain (p : Path ep s c flags t v i n log) (e : Entry g ep s)
    (j : Slot) (ins : Instr) (meaning : instruction i = ins)
    (exec : step ins t = u) (live : u.ms = none)
    (sp : u.regs.rsp = t.regs.rsp) (src : u.regs.rbx = t.regs.rbx)
    (ctx : u.regs.rbp = t.regs.rbp) (evt : u.regs.r12 = t.regs.r12) (mem : u.mem = t.mem)
    (edge : u.rip = pcAt s.rip j)
    (obs : observe t ins = ⟨t.rip, widths[i.val]!, none, none⟩)
    (rd : (layout ep s).read i.val = none)
    (wr : (layout ep s).write i.val = none)
    (user : regular i.val = true) (succ : next (layout ep s) c.replies i.val = j.val) :
    Path ep s c flags u v j (n + 1) log := by
  refine p.advance e j ins meaning exec (p.work.same live sp src ctx evt mem) edge ?_
    (AccessWithin.noData rd wr) user succ (by intro a _; rw [mem])
  rw [obs, p.pc, projected, rd, wr]; rfl

end Discv5.ShellOpen.X86_64.MacOS
