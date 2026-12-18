import ImportedProofs.Discv5HandleMessage.X86_64Fill

namespace Discv5.HandleMessage.X86_64
open X86 Discv5.Baseline
open Discv5.NodeAdd.X86_64 (Access continuation)

set_option maxRecDepth 38000
set_option maxHeartbeats 6000000

open SendMessage (Layout Word)
open Crypto.X86_64 (byteView byteView_read64)

variable {l : Layout} {plaintext body : ByteArray} {offset : Nat} {tag : UInt8}
variable {initial s : Cpu}

def enterTrace (base : Address) (l : Layout) :=
  itemsTrace base ++ itemsCapacityTrace base (OnPong.itemsArea l).base ++ decodeArgsTrace base

def enterState (base : Address) (l : Layout) (s : Cpu) :=
  let t := itemsState base s
  let u := itemsCapacityState base (OnPong.itemsArea l).base t
  decodeArgsState base u

theorem enter_run (entry : SaveEntry initial) (cur : Cursor initial 23 s)
    (work : s.regs.r15 = l.scratch.base)
    (free : CodeFree initial (OnPong.itemsArea l).base) :
    Replay initial.rip (continuation initial) s (enterTrace initial.rip l)
      (enterState initial.rip l s) ∧ Cursor initial 26 (enterState initial.rip l s) := by
  obtain ⟨a,t⟩ := items_run entry cur
  have addr : s.regs.r15 + 23776 + 0#64 = (OnPong.itemsArea l).base := by
    rw [work,BitVec.add_zero]; rfl
  obtain ⟨b,u⟩ := itemsCapacity_run entry t addr free
  obtain ⟨c,v⟩ := decodeArgs_run entry u
  exact ⟨(a.append b).append c,v⟩

theorem enter_args (base : Address) (l : Layout) (s : Cpu)
    (work : s.regs.r15 = l.scratch.base)
    (ptr : s.regs.r12 = (encodedArea l).base) :
    let t := enterState base l s
    t.regs.rdi = (encodedArea l).base ∧
      t.regs.rsi = (OnPong.itemsArea l).base ∧
      t.mem = s.mem.writeSize .q (OnPong.itemsArea l).base 40984 :=
  ⟨ptr,congrArg (· + 23776) work,rfl⟩

end Discv5.HandleMessage.X86_64
