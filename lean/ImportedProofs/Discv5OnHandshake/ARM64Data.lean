import ImportedProofs.Discv5OnHandshake.ARM64Compare

namespace Discv5.OnHandshake.ARM64
open Arm64 Discv5.Baseline
open Discv5.Bucket.ARM64 (Access continuation add_imm)
open Discv5.Action.ARM64 (move_gpr)

set_option maxRecDepth 38000
set_option maxHeartbeats 4000000

def readStateTrace (base addr : Address) : List Access := [⟨sitePC base 8,some (addr,8),none⟩]

def readStateState (base word : Address) (s : State) :=
  let t9 := update s 21 word (sitePC base 9)
  t9

theorem readState_run {initial s : State} {addr word : Address} (entry : SaveEntry initial)
    (cur : Cursor initial 8 s)
    (location : s.readReg64 (.gpr 28) + 8#64 = addr)
    (value : s.mem.read64 addr = word)
    (grant : s.mem.canRead addr 8 = true) :
    Replay initial.pc (continuation initial) s (readStateTrace initial.pc addr) (readStateState initial.pc word s) ∧
      Cursor initial 9 (readStateState initial.pc word s) := by
  obtain ⟨r8,c9⟩ := cur.load (j := 9) entry 21 28 8 addr word (by decide) location value rfl rfl grant
  exact ⟨r8,c9⟩

def readCountTrace (base addr : Address) : List Access := [⟨sitePC base 17,some (addr,8),none⟩]

def readCountState (base word : Address) (s : State) :=
  let t18 := update s 9 word (sitePC base 18)
  t18

theorem readCount_run {initial s : State} {addr word : Address} (entry : SaveEntry initial)
    (cur : Cursor initial 17 s)
    (location : s.readReg64 (.gpr 28) + 352#64 = addr)
    (value : s.mem.read64 addr = word)
    (grant : s.mem.canRead addr 8 = true) :
    Replay initial.pc (continuation initial) s (readCountTrace initial.pc addr) (readCountState initial.pc word s) ∧
      Cursor initial 18 (readCountState initial.pc word s) := by
  obtain ⟨r17,c18⟩ := cur.load (j := 18) entry 9 28 352 addr word (by decide) location value rfl rfl grant
  exact ⟨r17,c18⟩

def readVerdictTrace (base addr : Address) : List Access := [⟨sitePC base 53,some (addr,8),none⟩]

def readVerdictState (base word : Address) (s : State) :=
  let t54 := update s 9 word (sitePC base 54)
  t54

theorem readVerdict_run {initial s : State} {addr word : Address} (entry : SaveEntry initial)
    (cur : Cursor initial 53 s)
    (location : s.readReg64 (.gpr 9) + 0#64 = addr)
    (value : s.mem.read64 addr = word)
    (grant : s.mem.canRead addr 8 = true) :
    Replay initial.pc (continuation initial) s (readVerdictTrace initial.pc addr) (readVerdictState initial.pc word s) ∧
      Cursor initial 54 (readVerdictState initial.pc word s) := by
  obtain ⟨r53,c54⟩ := cur.load (j := 54) entry 9 9 0 addr word (by decide) location value rfl rfl grant
  exact ⟨r53,c54⟩

def sizeTrace (base addr : Address) : List Access := [⟨sitePC base 22,none,some (addr,8)⟩]

def sizeState (base addr word : Address) (s : State) :=
  let t23 := putWord s (sitePC base 23) addr word
  t23

theorem size_run {initial s : State} {addr word : Address} (entry : SaveEntry initial)
    (cur : Cursor initial 22 s)
    (location : s.readReg64 (.gpr 1) + 0#64 = addr)
    (value : s.readReg64 (.gpr 9) = word)
    (grant : s.mem.canWrite addr 8 = true)
    (sep : ∀ z < 8, ¬(callerCode initial).Contains (addr + BitVec.ofNat 64 z)) :
    Replay initial.pc (continuation initial) s (sizeTrace initial.pc addr) (sizeState initial.pc addr word s) ∧
      Cursor initial 23 (sizeState initial.pc addr word s) := by
  obtain ⟨r22,c23⟩ := cur.store (j := 23) entry (.gpr 9) 1 0 addr word location value rfl rfl grant sep
  exact ⟨r22,c23⟩

def consumeTrace (base addr : Address) : List Access := [⟨sitePC base 90,none,some (addr,8)⟩]

def consumeState (base addr word : Address) (s : State) :=
  let t91 := putWord s (sitePC base 91) addr word
  t91

theorem consume_run {initial s : State} {addr word : Address} (entry : SaveEntry initial)
    (cur : Cursor initial 90 s)
    (location : s.readReg64 (.gpr 19) + 64#64 = addr)
    (value : 0 = word)
    (grant : s.mem.canWrite addr 8 = true)
    (sep : ∀ z < 8, ¬(callerCode initial).Contains (addr + BitVec.ofNat 64 z)) :
    Replay initial.pc (continuation initial) s (consumeTrace initial.pc addr) (consumeState initial.pc addr word s) ∧
      Cursor initial 91 (consumeState initial.pc addr word s) := by
  obtain ⟨r90,c91⟩ := cur.store (j := 91) entry .xzr 19 64 addr word location value rfl rfl grant sep
  exact ⟨r90,c91⟩

theorem join_run {initial s : State} (entry : SaveEntry initial) (cur : Cursor initial 37 s) :
    Replay initial.pc (continuation initial) s [mark initial.pc 37] (s.setPC (sitePC initial.pc 43)) ∧
    Cursor initial 43 (s.setPC (sitePC initial.pc 43)) :=
  cur.jumpAt entry 24 rfl rfl

end Discv5.OnHandshake.ARM64
