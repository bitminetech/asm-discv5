import Proofs.Discv5OnFindNodeARM64Arithmetic
namespace Discv5.OnFindNode.ARM64
open Arm64 Discv5.Baseline
open Discv5.Bucket.ARM64 (Access continuation add_imm)
open Discv5.Action.ARM64 (move_gpr)

set_option maxRecDepth 38000
set_option maxHeartbeats 4000000

def beginUniqueTrace (base : Address) : List Access := [mark base 38,
  mark base 39,
  mark base 40]

def beginUniqueState (base : Address) (s : State) :=
  let t39 := update s 10 (13280) (sitePC base 39)
  let t40 := update t39 10 (t39.readReg64 (.gpr 28) + t39.readReg64 (.gpr 10)) (sitePC base 40)
  let t41 := update t40 11 (0) (sitePC base 41)
  t41

theorem beginUnique_run {initial s : State} (entry : SaveEntry initial)
    (cur : Cursor initial 38 s) :
    Replay initial.pc (continuation initial) s (beginUniqueTrace initial.pc) (beginUniqueState initial.pc s) ∧
      Cursor initial 41 (beginUniqueState initial.pc s) := by
  let t39 := update s 10 (13280) (sitePC initial.pc 39)
  let t40 := update t39 10 (t39.readReg64 (.gpr 28) + t39.readReg64 (.gpr 10)) (sitePC initial.pc 40)
  obtain ⟨r38,c39⟩ := cur.reg (j := 39) entry 10 (13280)
    (rfl) rfl rfl
  obtain ⟨r39,c40⟩ := c39.reg (j := 40) entry 10 (t39.readReg64 (.gpr 28) + t39.readReg64 (.gpr 10))
    (Discv5.Action.ARM64.add_gpr initial.pc t39 (.gpr 10) (.gpr 28) (.gpr 10)) rfl rfl
  obtain ⟨r40,c41⟩ := c40.reg (j := 41) entry 11 (0)
    (rfl) rfl rfl
  exact ⟨r38.append (r39.append (r40)),c41⟩

def priorDistanceTrace (base addr : Address) : List Access := [⟨sitePC base 43,some (addr,8),none⟩]

def priorDistanceState (base word : Address) (s : State) :=
  let t44 := update s 12 word (sitePC base 44)
  t44

theorem priorDistance_run {initial s : State} {addr word : Address} (entry : SaveEntry initial)
    (cur : Cursor initial 43 s)
    (location : s.readReg64 (.gpr 10) + (s.readReg64 (.gpr 11) <<< 3) = addr)
    (value : s.mem.read64 addr = word)
    (grant : s.mem.canRead addr 8 = true) :
    Replay initial.pc (continuation initial) s (priorDistanceTrace initial.pc addr) (priorDistanceState initial.pc word s) ∧
      Cursor initial 44 (priorDistanceState initial.pc word s) := by
  obtain ⟨r43,c44⟩ := cur.loadIndex (j := 44) entry 12 10 11 addr word location value rfl rfl grant
  exact ⟨r43,c44⟩

def skipPriorTrace (base : Address) : List Access := [mark base 46,
  mark base 47]

def skipPriorState (base : Address) (s : State) :=
  let t47 := update s 11 (s.readReg64 (.gpr 11) + 1) (sitePC base 47)
  let t48 := t47.setPC (sitePC base 41)
  t48

theorem skipPrior_run {initial s : State} (entry : SaveEntry initial)
    (cur : Cursor initial 46 s) :
    Replay initial.pc (continuation initial) s (skipPriorTrace initial.pc) (skipPriorState initial.pc s) ∧
      Cursor initial 41 (skipPriorState initial.pc s) := by
  let t47 := update s 11 (s.readReg64 (.gpr 11) + 1) (sitePC initial.pc 47)
  obtain ⟨r46,c47⟩ := cur.reg (j := 47) entry 11 (s.readReg64 (.gpr 11) + 1)
    (add_imm initial.pc s (.gpr 11) (.gpr 11) 1) rfl rfl
  obtain ⟨r47,c48⟩ := c47.jumpAt (j := 41) entry (-24) rfl rfl
  exact ⟨r46.append (r47),c48⟩

def putDistanceTrace (base addr : Address) : List Access := [⟨sitePC base 48,none,some (addr,8)⟩]

def putDistanceState (base addr word : Address) (s : State) :=
  let t49 := putWord s (sitePC base 49) addr word
  t49

theorem putDistance_run {initial s : State} {addr word : Address} (entry : SaveEntry initial)
    (cur : Cursor initial 48 s)
    (location : s.readReg64 (.gpr 10) + (s.readReg64 (.gpr 22) <<< 3) = addr)
    (value : s.readReg64 (.gpr 24) = word)
    (grant : s.mem.canWrite addr 8 = true)
    (sep : ∀ z < 8, ¬(callerCode initial).Contains (addr + BitVec.ofNat 64 z)) :
    Replay initial.pc (continuation initial) s (putDistanceTrace initial.pc addr) (putDistanceState initial.pc addr word s) ∧
      Cursor initial 49 (putDistanceState initial.pc addr word s) := by
  obtain ⟨r48,c49⟩ := cur.storeIndex (j := 49) entry (.gpr 24) 10 22 addr word location value rfl rfl grant sep
  exact ⟨r48,c49⟩

def addedDistanceTrace (base : Address) : List Access := [mark base 49,
  mark base 50]

def addedDistanceState (base : Address) (s : State) :=
  let t50 := update s 22 (s.readReg64 (.gpr 22) + 1) (sitePC base 50)
  let t51 := t50.setPC (sitePC base 25)
  t51

theorem addedDistance_run {initial s : State} (entry : SaveEntry initial)
    (cur : Cursor initial 49 s) :
    Replay initial.pc (continuation initial) s (addedDistanceTrace initial.pc) (addedDistanceState initial.pc s) ∧
      Cursor initial 25 (addedDistanceState initial.pc s) := by
  let t50 := update s 22 (s.readReg64 (.gpr 22) + 1) (sitePC initial.pc 50)
  obtain ⟨r49,c50⟩ := cur.reg (j := 50) entry 22 (s.readReg64 (.gpr 22) + 1)
    (add_imm initial.pc s (.gpr 22) (.gpr 22) 1) rfl rfl
  obtain ⟨r50,c51⟩ := c50.jumpAt (j := 25) entry (-100) rfl rfl
  exact ⟨r49.append (r50),c51⟩

end Discv5.OnFindNode.ARM64
