import ImportedProofs.Discv5OnHandshake.X86_64Compare

namespace Discv5.OnHandshake.X86_64
open X86 Discv5.Baseline
open Discv5.NodeAdd.X86_64 (Access continuation)

set_option maxRecDepth 38000
set_option maxHeartbeats 4000000

def readStateTrace (base addr : Address) : List Access := [readEvent base 8 addr 8]

def readStateState (base word : Address) (s : Cpu) :=
  let t9 := movePC s .r12 word (sitePC base 9)
  t9

theorem readState_run {initial s : Cpu} {addr word : Address} (entry : SaveEntry initial)
    (cur : Cursor initial 8 s)
    (location : s.regs.r15 + 8#64 = addr)
    (value : s.mem.readSize .q addr = word) :
    Replay initial.rip (continuation initial) s (readStateTrace initial.rip addr) (readStateState initial.rip word s) ∧
      Cursor initial 9 (readStateState initial.rip word s) := by
  have run := cur.loadAt (j := 9) entry .r12 .r15 8 4 rfl rfl
  have loc : s.regs.get .r15 + (8 : Address) = addr := location
  dsimp only at run
  rw [loc,value] at run
  obtain ⟨r8,c9⟩ := run
  exact ⟨r8,c9⟩

theorem size_run {initial s : Cpu} {addr : Address} (entry : SaveEntry initial)
    (cur : Cursor initial 21 s) (location : s.regs.rsi + 0#64 = addr)
    (sep : ∀ z < 8, ¬(callerCode initial).Contains (addr + BitVec.ofNat 64 z)) :
    let t := putWord s (sitePC initial.rip 22) addr 10240
    Replay initial.rip (continuation initial) s [writeEvent initial.rip 21 addr] t ∧
    Cursor initial 22 t :=
  cur.store entry .rsi 0 addr 10240 7 location (.inl rfl) rfl sep

theorem consume_run {initial s : Cpu} {addr : Address} (entry : SaveEntry initial)
    (cur : Cursor initial 81 s) (location : s.regs.rbx + 64#64 = addr)
    (sep : ∀ z < 8, ¬(callerCode initial).Contains (addr + BitVec.ofNat 64 z)) :
    let t := putWord s (sitePC initial.rip 82) addr 0
    Replay initial.rip (continuation initial) s [writeEvent initial.rip 81 addr] t ∧
    Cursor initial 82 t :=
  cur.store entry .rbx 64 addr 0 8 location (.inl rfl) rfl sep

theorem join_run {initial s : Cpu} (entry : SaveEntry initial)
    (cur : Cursor initial 35 s) (valid : canonical (sitePC initial.rip 42) = true) :
    Replay initial.rip (continuation initial) s [event initial.rip 35] (s.setRip (sitePC initial.rip 42)) ∧
    Cursor initial 42 (s.setRip (sitePC initial.rip 42)) :=
  cur.jumpAt entry 2 24 rfl rfl valid

end Discv5.OnHandshake.X86_64
