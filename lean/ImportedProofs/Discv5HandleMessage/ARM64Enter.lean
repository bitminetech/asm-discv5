import ImportedProofs.Discv5HandleMessage.ARM64Fill

namespace Discv5.HandleMessage.ARM64
open Arm64 Discv5.Baseline
open Discv5.Bucket.ARM64 (Access continuation add_imm)
open Discv5.Action.ARM64 (move_gpr)

set_option maxRecDepth 38000
set_option maxHeartbeats 6000000

open SendMessage (Layout Word)

variable {l : Layout} {plaintext body : ByteArray} {offset : Nat} {tag : UInt8}
variable {initial s : State}

def enterTrace (base : Address) (l : Layout) :=
  itemsTrace base ++ itemsCapacityTrace base (OnPong.itemsArea l).base ++ decodeArgsTrace base

def enterState (base : Address) (l : Layout) (s : State) :=
  let t := itemsState base s
  let u := itemsCapacityState base (OnPong.itemsArea l).base 40984 t
  decodeArgsState base u

private theorem prepared (base : Address) (s : State) :
    (itemsState base s).readReg64 (.gpr 1) = s.readReg64 (.gpr 28) + 23776 ∧
    (itemsState base s).readReg64 (.gpr 9) = 40984 ∧
    (itemsState base s).readReg64 (.gpr 21) = s.readReg64 (.gpr 21) ∧
    (itemsState base s).mem = s.mem :=
  ⟨rfl,rfl,rfl,rfl⟩

private theorem placed (base addr : Address) (s : State) :
    let t := decodeArgsState base (itemsCapacityState base addr 40984 s)
    t.readReg64 (.gpr 0) = s.readReg64 (.gpr 21) ∧
    t.readReg64 (.gpr 1) = s.readReg64 (.gpr 1) ∧
    t.mem = s.mem.write64 addr 40984 :=
  ⟨rfl,rfl,rfl⟩

theorem enter_run (entry : SaveEntry initial) (cur : Cursor initial 28 s)
    (work : s.readReg64 (.gpr 28) = l.scratch.base)
    (grant : s.mem.canWrite (OnPong.itemsArea l).base 8 = true)
    (free : CodeFree initial (OnPong.itemsArea l).base) :
    Replay initial.pc (continuation initial) s (enterTrace initial.pc l)
      (enterState initial.pc l s) ∧ Cursor initial 33 (enterState initial.pc l s) := by
  obtain ⟨a,t⟩ := items_run entry cur
  obtain ⟨dst,cap,_,mem⟩ := prepared initial.pc s
  rw [work] at dst
  have addr : (itemsState initial.pc s).readReg64 (.gpr 1) + 0#64 = (OnPong.itemsArea l).base :=
    (BitVec.add_zero _).trans dst
  rw [← mem] at grant
  obtain ⟨b,u⟩ := itemsCapacity_run entry t addr cap grant free
  obtain ⟨c,v⟩ := decodeArgs_run entry u
  exact ⟨(a.append b).append c,v⟩

theorem enter_args (base : Address) (l : Layout) (s : State)
    (work : s.readReg64 (.gpr 28) = l.scratch.base)
    (ptr : s.readReg64 (.gpr 21) = (encodedArea l).base) :
    let t := enterState base l s
    t.readReg64 (.gpr 0) = (encodedArea l).base ∧
      t.readReg64 (.gpr 1) = (OnPong.itemsArea l).base ∧
      t.mem = s.mem.write64 (OnPong.itemsArea l).base 40984 := by
  obtain ⟨dst,_,src,mem⟩ := prepared base s
  obtain ⟨a,b,c⟩ := placed base (OnPong.itemsArea l).base (itemsState base s)
  rw [work] at dst
  rw [mem] at c
  exact ⟨a.trans (src.trans ptr),b.trans dst,c⟩

end Discv5.HandleMessage.ARM64
