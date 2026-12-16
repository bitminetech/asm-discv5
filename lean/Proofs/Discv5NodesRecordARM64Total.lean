import Proofs.Discv5NodesRecordARM64Expand

namespace Discv5.NodesRecord.ARM64
open Arm64 Discv5.Baseline
open Discv5.Bucket.ARM64 (Access continuation)

set_option maxRecDepth 24000
set_option maxHeartbeats 2500000

open Discv5.Model.Closer.ARM64 (compareFlags)

def totalTarget (size : Address) : Site := if 300 < size.toNat then 112 else 26

def totalTrace (base : Address) := [mark base 23,mark base 24,mark base 25]

def measured (s : State) (base size : Address) :=
  ((s.writeReg64 (.gpr 24) size).setPState (compareFlags size 300#64)).setPC
    (sitePC base (totalTarget size))

theorem total_run {initial s : State} (entry : SaveEntry initial)
    (cursor : AfterCursor initial 23 s) {n k : Address}
    (payload : s.readReg64 (.gpr 11) = n) (header : s.readReg64 (.gpr 23) = k) :
    Replay initial.pc (continuation initial) s (totalTrace initial.pc) (measured s initial.pc (n+k)) ∧
    AfterCursor initial (totalTarget (n+k)) (measured s initial.pc (n+k)) := by
  let a := writePC s 24 (n+k) (sitePC initial.pc 24)
  let b := (a.setPState (compareFlags (n+k) 300#64)).setPC (sitePC initial.pc 25)
  obtain ⟨r23,ca⟩ := cursor.reg (j := 24) entry 24 (n+k) (by
    rw [← payload,← header]
    exact Action.ARM64.add_gpr initial.pc s (.gpr 24) (.gpr 11) (.gpr 23)) rfl rfl
  change AfterCursor initial 24 a at ca
  have cmp : (program initial.pc).evalInst instructions[24]! a = b := by
    change (a.setPState (compareFlags (n+k) 300#64)).setPC (a.pc+4#64) = _
    rw [ca.pc,site_edge _ 24 25 _ rfl]
  have r24 := ca.instruction entry cmp (show observe a instructions[24]! = mark initial.pc 24 from rfl)
  have cb : AfterCursor initial 25 b := ⟨rfl,cursor.live,cursor.saved,cursor.sp⟩
  have branch : (program initial.pc).evalInst instructions[25]! b = measured s initial.pc (n+k) := by
    change (if ConditionHolds .HI (compareFlags (n+k) 300#64) then b.setPC (b.pc+348#64)
      else b.setPC (b.pc+4#64)) = b.setPC (sitePC initial.pc (totalTarget (n+k)))
    rw [ChallengeFind.ARM64.compare_hi,cb.pc]
    change (if decide (300 < (n+k).toNat) then _ else _) = _
    by_cases high : 300 < (n+k).toNat
    · rw [if_pos (decide_eq_true high),totalTarget,if_pos high,site_edge _ 25 112 _ rfl]
    · rw [if_neg (fun yes => high (of_decide_eq_true yes)),totalTarget,if_neg high,site_edge _ 25 26 _ rfl]
  have r25 := cb.instruction entry branch (show observe b instructions[25]! = mark initial.pc 25 from rfl)
  exact ⟨r23.append (r24.append r25),rfl,cursor.live,cursor.saved,cursor.sp⟩

end Discv5.NodesRecord.ARM64
