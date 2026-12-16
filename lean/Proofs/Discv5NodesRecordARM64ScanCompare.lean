import Proofs.Discv5NodesRecordARM64ScanGuard

namespace Discv5.NodesRecord.ARM64
open Arm64 Discv5.Baseline
open Discv5.Bucket.ARM64 (Access continuation)
open Discv5.Model.Closer.ARM64 (compareFlags compare_zero)

set_option maxRecDepth 30000
set_option maxHeartbeats 2400000

def matchSite (word needle : Address) : Site := if word = needle then 73 else 71

def matchTrace (base ptr : Address) : List Access :=
  [⟨sitePC base 68,some (ptr,2),none⟩,mark base 69,mark base 70]

def compared (s : State) (base ptr word needle : Address) :=
  let a := update (s.writeReg64 (.gpr 11) (ptr+2#64)) 12 word (sitePC base 69)
  (a.setPState (compareFlags word needle)).setPC (sitePC base (matchSite word needle))

theorem compare_run {initial s : State} {ptr word needle : Address} (entry : SaveEntry initial)
    (cursor : Cursor initial 68 s) (pointer : s.readReg64 (.gpr 11) = ptr)
    (arg : s.readReg64 .x0 = needle)
    (grant : s.mem.canRead ptr 2 = true) (data : half s.mem.read8 ptr = word) :
    Replay initial.pc (continuation initial) s (matchTrace initial.pc ptr) (compared s initial.pc ptr word needle) ∧
    Cursor initial (matchSite word needle) (compared s initial.pc ptr word needle) := by
  let a := update (s.writeReg64 (.gpr 11) (ptr+2#64)) 12 word (sitePC initial.pc 69)
  let b := (a.setPState (compareFlags word needle)).setPC (sitePC initial.pc 70)
  have load : (program initial.pc).evalInst instructions[68]! s = a := by
    rw [load_half _ _ (by rw [pointer]; exact grant),pointer,data,cursor.pc,site_edge _ 68 69 _ rfl]
  have r68 := retire_at entry 68 cursor.image cursor.live cursor.pc load
  change Replay _ _ s [⟨s.pc,some (s.readReg64 (.gpr 11),2),none⟩] a at r68
  rw [pointer,cursor.pc] at r68
  have cmp : (program initial.pc).evalInst instructions[69]! a = b := by
    change (Action.ARM64.program initial.pc).evalInst (.addSubShift .W64 .SUBS .xzr (.gpr 12) .x0 .LSL 0) a = _
    rw [Action.ARM64.compare_gpr]
    change (a.setPState (compareFlags word (s.readReg64 .x0))).setPC (a.pc+4#64) = _
    rw [arg,show a.pc = sitePC initial.pc 69 from rfl,site_edge _ 69 70 _ rfl]
  have r69 := retire_at (current := a) entry 69 cursor.image cursor.live rfl cmp
  have branch : (program initial.pc).evalInst instructions[70]! b = compared s initial.pc ptr word needle := by
    change (if (compareFlags word needle).z then b.setPC (b.pc+12#64) else b.setPC (b.pc+4#64)) =
      b.setPC (sitePC initial.pc (matchSite word needle))
    rw [compare_zero,show b.pc = sitePC initial.pc 70 from rfl]
    by_cases hit : word = needle
    · rw [if_pos (decide_eq_true hit),matchSite,if_pos hit,site_edge _ 70 73 _ rfl]
    · rw [if_neg (fun e => hit (of_decide_eq_true e)),matchSite,if_neg hit,site_edge _ 70 71 _ rfl]
  have r70 := retire_at (current := b) entry 70 cursor.image cursor.live rfl branch
  exact ⟨r68.append (r69.append r70),rfl,cursor.live,cursor.image⟩

def retryTrace (base : Address) := [mark base 71,mark base 72]

def retryState (s : State) (base count : Address) :=
  update s 10 (count-1#64) (sitePC base 67)

theorem retry_run {initial s : State} {count : Address} (entry : SaveEntry initial)
    (cursor : Cursor initial 71 s) (remaining : s.readReg64 (.gpr 10) = count) :
    Replay initial.pc (continuation initial) s (retryTrace initial.pc) (retryState s initial.pc count) ∧
    Cursor initial 67 (retryState s initial.pc count) := by
  let t := update s 10 (count-1#64) (sitePC initial.pc 72)
  obtain ⟨r71,c72⟩ := cursor.reg (j := 72) entry 10 (count-1#64) (by
    rw [← remaining]
    exact Action.ARM64.sub_imm initial.pc s (.gpr 10) (.gpr 10) 1) rfl rfl
  have jump : (program initial.pc).evalInst instructions[72]! t = retryState s initial.pc count := by
    change t.setPC (t.pc+(-20#64)) = _
    rw [show t.pc = sitePC initial.pc 72 from rfl,site_edge _ 72 67 _ rfl]
    rfl
  have r72 := retire_at (current := t) entry 72 c72.image c72.live c72.pc jump
  exact ⟨r71.append r72,rfl,cursor.live,cursor.image⟩

end Discv5.NodesRecord.ARM64
