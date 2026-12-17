import Proofs.Discv5OnNodesX86_64InputTests
namespace Discv5.OnNodes.X86_64
open X86 Discv5.Baseline
open Discv5.NodeAdd.X86_64 (Access continuation)

set_option maxRecDepth 38000
set_option maxHeartbeats 4000000

def takeTotalTrace (base addr : Address) : List Access := [writeEvent base 17 addr]

def takeTotalState (base addr word : Address) (s : Cpu) :=
  let t18 := putWord s (sitePC base 18) addr word
  t18

theorem takeTotal_run {initial s : Cpu} {addr word : Address} (entry : SaveEntry initial)
    (cur : Cursor initial 17 s)
    (location : s.regs.rsp + 0#64 = addr)
    (value : s.regs.rax = word)
    (sep : ∀ z < 8, ¬(callerCode initial).Contains (addr + BitVec.ofNat 64 z)) :
    Replay initial.rip (continuation initial) s (takeTotalTrace initial.rip addr) (takeTotalState initial.rip addr word s) ∧
      Cursor initial 18 (takeTotalState initial.rip addr word s) := by
  obtain ⟨r17,c18⟩ := cur.store (j := 18) entry .rsp 0 addr word 4 location (Or.inr ⟨.rax,rfl,value⟩) rfl sep
  exact ⟨r17,c18⟩

def saveListTrace (base addr : Address) : List Access := [writeEvent base 25 addr]

def saveListState (base addr word : Address) (s : Cpu) :=
  let t26 := putWord s (sitePC base 26) addr word
  t26

theorem saveList_run {initial s : Cpu} {addr word : Address} (entry : SaveEntry initial)
    (cur : Cursor initial 25 s)
    (location : s.regs.rsp + 8#64 = addr)
    (value : s.regs.rax = word)
    (sep : ∀ z < 8, ¬(callerCode initial).Contains (addr + BitVec.ofNat 64 z)) :
    Replay initial.rip (continuation initial) s (saveListTrace initial.rip addr) (saveListState initial.rip addr word s) ∧
      Cursor initial 26 (saveListState initial.rip addr word s) := by
  obtain ⟨r25,c26⟩ := cur.store (j := 26) entry .rsp 8 addr word 5 location (Or.inr ⟨.rax,rfl,value⟩) rfl sep
  exact ⟨r25,c26⟩

end Discv5.OnNodes.X86_64
