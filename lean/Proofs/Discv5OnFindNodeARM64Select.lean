import Proofs.Discv5OnFindNodeARM64Arithmetic
namespace Discv5.OnFindNode.ARM64
open Arm64 Discv5.Baseline
open Discv5.Bucket.ARM64 (Access continuation add_imm)
open Discv5.Action.ARM64 (move_gpr)

set_option maxRecDepth 38000
set_option maxHeartbeats 4000000

def beginSelectTrace (base : Address) : List Access := [mark base 51,
  mark base 52]

def beginSelectState (base : Address) (s : State) :=
  let t52 := update s 23 (0) (sitePC base 52)
  let t53 := update t52 27 (0) (sitePC base 53)
  t53

theorem beginSelect_run {initial s : State} (entry : SaveEntry initial)
    (cur : Cursor initial 51 s) :
    Replay initial.pc (continuation initial) s (beginSelectTrace initial.pc) (beginSelectState initial.pc s) ∧
      Cursor initial 53 (beginSelectState initial.pc s) := by
  let t52 := update s 23 (0) (sitePC initial.pc 52)
  obtain ⟨r51,c52⟩ := cur.reg (j := 52) entry 23 (0)
    (rfl) rfl rfl
  obtain ⟨r52,c53⟩ := c52.reg (j := 53) entry 27 (0)
    (rfl) rfl rfl
  exact ⟨r51.append (r52),c53⟩

def nextDistanceTrace (base addr : Address) : List Access := [mark base 57,
  mark base 58,
  ⟨sitePC base 59,some (addr,8),none⟩,
  mark base 60]

def nextDistanceState (base word : Address) (s : State) :=
  let t58 := update s 9 (13280) (sitePC base 58)
  let t59 := update t58 9 (t58.readReg64 (.gpr 28) + t58.readReg64 (.gpr 9)) (sitePC base 59)
  let t60 := update t59 24 word (sitePC base 60)
  let t61 := update t60 27 (t60.readReg64 (.gpr 27) + 1) (sitePC base 61)
  t61

theorem nextDistance_run {initial s : State} {addr word : Address} (entry : SaveEntry initial)
    (cur : Cursor initial 57 s)
    (location : (s.readReg64 (.gpr 28) + 13280#64) + (s.readReg64 (.gpr 27) <<< 3) = addr)
    (value : s.mem.read64 addr = word)
    (grant : s.mem.canRead addr 8 = true) :
    Replay initial.pc (continuation initial) s (nextDistanceTrace initial.pc addr) (nextDistanceState initial.pc word s) ∧
      Cursor initial 61 (nextDistanceState initial.pc word s) := by
  let t58 := update s 9 (13280) (sitePC initial.pc 58)
  let t59 := update t58 9 (t58.readReg64 (.gpr 28) + t58.readReg64 (.gpr 9)) (sitePC initial.pc 59)
  let t60 := update t59 24 word (sitePC initial.pc 60)
  obtain ⟨r57,c58⟩ := cur.reg (j := 58) entry 9 (13280)
    (rfl) rfl rfl
  obtain ⟨r58,c59⟩ := c58.reg (j := 59) entry 9 (t58.readReg64 (.gpr 28) + t58.readReg64 (.gpr 9))
    (Discv5.Action.ARM64.add_gpr initial.pc t58 (.gpr 9) (.gpr 28) (.gpr 9)) rfl rfl
  obtain ⟨r59,c60⟩ := c59.loadIndex (j := 60) entry 24 9 27 addr word location value rfl rfl grant
  obtain ⟨r60,c61⟩ := c60.reg (j := 61) entry 27 (t60.readReg64 (.gpr 27) + 1)
    (add_imm initial.pc t60 (.gpr 27) (.gpr 27) 1) rfl rfl
  exact ⟨r57.append (r58.append (r59.append (r60))),c61⟩

def selfAddressTrace (base : Address) : List Access := [mark base 62,
  mark base 63]

def selfAddressState (base : Address) (s : State) :=
  let t63 := update s 9 (13408) (sitePC base 63)
  let t64 := update t63 9 (t63.readReg64 (.gpr 28) + t63.readReg64 (.gpr 9)) (sitePC base 64)
  t64

theorem selfAddress_run {initial s : State} (entry : SaveEntry initial)
    (cur : Cursor initial 62 s) :
    Replay initial.pc (continuation initial) s (selfAddressTrace initial.pc) (selfAddressState initial.pc s) ∧
      Cursor initial 64 (selfAddressState initial.pc s) := by
  let t63 := update s 9 (13408) (sitePC initial.pc 63)
  obtain ⟨r62,c63⟩ := cur.reg (j := 63) entry 9 (13408)
    (rfl) rfl rfl
  obtain ⟨r63,c64⟩ := c63.reg (j := 64) entry 9 (t63.readReg64 (.gpr 28) + t63.readReg64 (.gpr 9))
    (Discv5.Action.ARM64.add_gpr initial.pc t63 (.gpr 9) (.gpr 28) (.gpr 9)) rfl rfl
  exact ⟨r62.append (r63),c64⟩

def putSelfTrace (base addr : Address) : List Access := [⟨sitePC base 64,none,some (addr,8)⟩]

def putSelfState (base addr word : Address) (s : State) :=
  let t65 := putWord s (sitePC base 65) addr word
  t65

theorem putSelf_run {initial s : State} {addr word : Address} (entry : SaveEntry initial)
    (cur : Cursor initial 64 s)
    (location : s.readReg64 (.gpr 9) + (s.readReg64 (.gpr 23) <<< 3) = addr)
    (value : 0#64 = word)
    (grant : s.mem.canWrite addr 8 = true)
    (sep : ∀ z < 8, ¬(callerCode initial).Contains (addr + BitVec.ofNat 64 z)) :
    Replay initial.pc (continuation initial) s (putSelfTrace initial.pc addr) (putSelfState initial.pc addr word s) ∧
      Cursor initial 65 (putSelfState initial.pc addr word s) := by
  obtain ⟨r64,c65⟩ := cur.storeIndex (j := 65) entry .xzr 9 23 addr word location value rfl rfl grant sep
  exact ⟨r64,c65⟩

def addedSelfTrace (base : Address) : List Access := [mark base 65,
  mark base 66]

def addedSelfState (base : Address) (s : State) :=
  let t66 := update s 23 (s.readReg64 (.gpr 23) + 1) (sitePC base 66)
  let t67 := t66.setPC (sitePC base 53)
  t67

theorem addedSelf_run {initial s : State} (entry : SaveEntry initial)
    (cur : Cursor initial 65 s) :
    Replay initial.pc (continuation initial) s (addedSelfTrace initial.pc) (addedSelfState initial.pc s) ∧
      Cursor initial 53 (addedSelfState initial.pc s) := by
  let t66 := update s 23 (s.readReg64 (.gpr 23) + 1) (sitePC initial.pc 66)
  obtain ⟨r65,c66⟩ := cur.reg (j := 66) entry 23 (s.readReg64 (.gpr 23) + 1)
    (add_imm initial.pc s (.gpr 23) (.gpr 23) 1) rfl rfl
  obtain ⟨r66,c67⟩ := c66.jumpAt (j := 53) entry (-52) rfl rfl
  exact ⟨r65.append (r66),c67⟩

end Discv5.OnFindNode.ARM64
