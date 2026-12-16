import Proofs.Discv5NodesRecordARM64Skip
import Proofs.Discv5NodesRecordARM64Width

namespace Discv5.NodesRecord.ARM64
open Arm64 Discv5.Baseline
open Discv5.Bucket.ARM64 (Access continuation)
open Discv5.Model.Closer.ARM64 (compareFlags)

set_option maxRecDepth 18000
set_option maxHeartbeats 2000000

def lengthTarget (n : Address) : Site := if 55 < n.toNat then 18 else 23

def lengthTrace (base item : Address) : List Access :=
  [⟨sitePC base 14,some (item+16#64,8),none⟩,mark base 15,mark base 16,mark base 17]

def tested (s : State) (base n : Address) : State :=
  let a := s.writeReg64 (.gpr 11) n
  let b := a.writeReg64 (.gpr 23) 1#64
  (b.setPState (compareFlags n 55#64)).setPC (sitePC base (lengthTarget n))

theorem length_run {initial s : State} (entry : SaveEntry initial)
    (cursor : AfterCursor initial 14 s) {item n : Address}
    (arg : s.readReg64 (.gpr 19) = item) (grant : s.mem.canRead (item+16#64) 8 = true)
    (data : s.mem.read64 (item+16#64) = n) :
    Replay initial.pc (continuation initial) s (lengthTrace initial.pc item) (tested s initial.pc n) ∧
    AfterCursor initial (lengthTarget n) (tested s initial.pc n) := by
  let a := (s.writeReg64 (.gpr 11) n).setPC (sitePC initial.pc 15)
  let b := (a.writeReg64 (.gpr 23) 1#64).setPC (sitePC initial.pc 16)
  let c := (b.setPState (compareFlags n 55#64)).setPC (sitePC initial.pc 17)
  have readable : s.mem.canRead (s.readReg64 (.gpr 19) + 16#64) 8 = true := by rw [arg]; exact grant
  have load : (program initial.pc).evalInst instructions[14]! s = a := by
    change (Discv5.Action.ARM64.program initial.pc).evalInst
      (.ldr .W64 .X64 false (.gpr 11) (.Offset (.gpr 19) 16#64)) s = _
    rw [Action.ARM64.load_gpr _ _ _ _ _ readable,arg,data]
    change (s.writeReg64 _ _).setPC (s.pc+4#64) = _
    rw [cursor.pc,site_edge _ 14 15 _ rfl]
  have obs : observe s instructions[14]! = ⟨sitePC initial.pc 14,some (item+16#64,8),none⟩ := by
    change (⟨s.pc,some (s.readReg64 (.gpr 19)+16#64,8),none⟩ : Access) = _
    rw [arg,cursor.pc]
  have r14 := cursor.instruction entry load obs
  have ca : AfterCursor initial 15 a := ⟨rfl,cursor.live,cursor.saved,cursor.sp⟩
  have set : (program initial.pc).evalInst instructions[15]! a = b := by
    change (a.writeReg64 (.gpr 23) 1#64).setPC (a.pc+4#64) = _
    rw [ca.pc,site_edge _ 15 16 _ rfl]
  have r15 := ca.instruction entry set (show observe a instructions[15]! = mark initial.pc 15 from rfl)
  have cb : AfterCursor initial 16 b := ⟨rfl,cursor.live,cursor.saved,cursor.sp⟩
  have cmp : (program initial.pc).evalInst instructions[16]! b = c := by
    change (b.setPState (compareFlags n 55#64)).setPC (b.pc+4#64) = _
    rw [cb.pc,site_edge _ 16 17 _ rfl]
  have r16 := cb.instruction entry cmp (show observe b instructions[16]! = mark initial.pc 16 from rfl)
  have cc : AfterCursor initial 17 c := ⟨rfl,cursor.live,cursor.saved,cursor.sp⟩
  have branch : (program initial.pc).evalInst instructions[17]! c = tested s initial.pc n := by
    change (if !(ConditionHolds .HI (compareFlags n 55#64)) then c.setPC (c.pc+24#64)
      else c.setPC (c.pc+4#64)) = c.setPC (sitePC initial.pc (lengthTarget n))
    rw [ChallengeFind.ARM64.compare_hi,cc.pc]
    change (if !decide (55 < n.toNat) then _ else _) = _
    by_cases high : 55 < n.toNat
    · rw [if_neg (by simp [high]),lengthTarget,if_pos high,site_edge _ 17 18 _ rfl]
    · rw [if_pos (by simp [high]),lengthTarget,if_neg high,site_edge _ 17 23 _ rfl]
  have r17 := cc.instruction entry branch (show observe c instructions[17]! = mark initial.pc 17 from rfl)
  exact ⟨r14.append (r15.append (r16.append r17)),rfl,cursor.live,cursor.saved,cursor.sp⟩

end Discv5.NodesRecord.ARM64
