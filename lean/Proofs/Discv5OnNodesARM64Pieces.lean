import Proofs.Discv5OnNodesARM64InputTests
namespace Discv5.OnNodes.ARM64
open Arm64 Discv5.Baseline
open Discv5.Bucket.ARM64 (Access continuation add_imm)
open Discv5.Action.ARM64 (move_gpr)

set_option maxRecDepth 38000
set_option maxHeartbeats 4000000

def readSizeTrace (base addr : Address) : List Access := [⟨sitePC base 8,some (addr,8),none⟩]

def readSizeState (base word : Address) (s : State) :=
  let t9 := update s 9 word (sitePC base 9)
  t9

theorem readSize_run {initial s : State} {addr word : Address} (entry : SaveEntry initial)
    (cur : Cursor initial 8 s)
    (location : s.readReg64 (.gpr 28) + 72#64 = addr)
    (value : s.mem.read64 addr = word)
    (grant : s.mem.canRead addr 8 = true) :
    Replay initial.pc (continuation initial) s (readSizeTrace initial.pc addr) (readSizeState initial.pc word s) ∧
      Cursor initial 9 (readSizeState initial.pc word s) := by
  obtain ⟨r8,c9⟩ := cur.load (j := 9) entry 9 28 72 addr word  (by decide) location value rfl rfl grant
  exact ⟨r8,c9⟩

def takeTotalTrace (base : Address) : List Access := [mark base 17]

def takeTotalState (base : Address) (s : State) :=
  let t18 := update s 25 (s.readReg64 (.gpr 0)) (sitePC base 18)
  t18

theorem takeTotal_run {initial s : State} (entry : SaveEntry initial)
    (cur : Cursor initial 17 s) :
    Replay initial.pc (continuation initial) s (takeTotalTrace initial.pc) (takeTotalState initial.pc s) ∧
      Cursor initial 18 (takeTotalState initial.pc s) := by
  obtain ⟨r17,c18⟩ := cur.reg (j := 18) entry 25 (s.readReg64 (.gpr 0))
    (move_gpr initial.pc s (.gpr 25) (.gpr 0)) rfl rfl
  exact ⟨r17,c18⟩

def readKindTrace (base addr : Address) : List Access := [mark base 22,
  ⟨sitePC base 23,some (addr,8),none⟩]

def readKindState (base word : Address) (s : State) :=
  let t23 := update s 24 (s.readReg64 (.gpr 0)) (sitePC base 23)
  let t24 := update t23 9 word (sitePC base 24)
  t24

theorem readKind_run {initial s : State} {addr word : Address} (entry : SaveEntry initial)
    (cur : Cursor initial 22 s)
    (location : s.readReg64 (.gpr 0) + 0#64 = addr)
    (value : s.mem.read64 addr = word)
    (grant : s.mem.canRead addr 8 = true) :
    Replay initial.pc (continuation initial) s (readKindTrace initial.pc addr) (readKindState initial.pc word s) ∧
      Cursor initial 24 (readKindState initial.pc word s) := by
  let t23 := update s 24 (s.readReg64 (.gpr 0)) (sitePC initial.pc 23)
  obtain ⟨r22,c23⟩ := cur.reg (j := 23) entry 24 (s.readReg64 (.gpr 0))
    (move_gpr initial.pc s (.gpr 24) (.gpr 0)) rfl rfl
  obtain ⟨r23,c24⟩ := c23.load (j := 24) entry 9 24 0 addr word  (by decide) location value rfl rfl grant
  exact ⟨r22.append (r23),c24⟩

end Discv5.OnNodes.ARM64
