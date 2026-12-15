import Proofs.Discv5OnAddNodeARM64Saved
import Proofs.Discv5ChallengeFindARM64Control

namespace Discv5.OnAddNode.ARM64

open Arm64 Discv5.Baseline
open Discv5.Bucket.ARM64 (Access stack continuation pushed setupTrace)
open Discv5.Model.Closer.ARM64 (compareFlags)
open Discv5.Action.ARM64 (move_gpr load_gpr)

set_option maxRecDepth 7500
set_option maxHeartbeats 800000

def mark (base : Address) (i : Site) : Access := ⟨sitePC base i,none,none⟩

def guardTrace (initial : State) (event : Address) : List Access :=
  [mark initial.pc 7,mark initial.pc 8,⟨sitePC initial.pc 9,some (event+16#64,8),none⟩,
    mark initial.pc 10,mark initial.pc 11]

def guardTarget (len : Address) : Site := if 300 < len.toNat then 37 else 12

def guarded (initial s : State) (len : Address) : State :=
  let a := s.writeReg64 (.gpr 28) (s.readReg64 .x0)
  let b := a.writeReg64 (.gpr 19) (s.readReg64 .x1)
  let c := b.writeReg64 (.gpr 20) len
  (c.setPState (compareFlags len 300#64)).setPC (sitePC initial.pc (guardTarget len))

theorem guard_run {initial s : State} (entry : SaveEntry initial)
    (cursor : AfterCursor initial 7 s) {event len : Address}
    (ev : s.readReg64 .x1 = event) (grant : s.mem.canRead (event+16#64) 8 = true)
    (count : s.mem.read64 (event+16#64) = len) :
    Replay initial.pc (continuation initial) s (guardTrace initial event) (guarded initial s len) ∧
    AfterCursor initial (guardTarget len) (guarded initial s len) := by
  let a := (s.writeReg64 (.gpr 28) (s.readReg64 .x0)).setPC (sitePC initial.pc 8)
  let b := (a.writeReg64 (.gpr 19) (s.readReg64 .x1)).setPC (sitePC initial.pc 9)
  let c := (b.writeReg64 (.gpr 20) len).setPC (sitePC initial.pc 10)
  let d := (c.setPState (compareFlags len 300#64)).setPC (sitePC initial.pc 11)
  have first : (program initial.pc).evalInst instructions[7]! s = a := by
    change (Discv5.Action.ARM64.program initial.pc).evalInst
      (.logicalShift .W64 .ORR (.gpr 28) .xzr .x0 .LSL 0) s = _
    rw [move_gpr]
    change (s.writeReg64 _ _).setPC (s.pc+4#64) = _
    rw [cursor.pc,site_edge _ 7 8 _ rfl]
  have r7 := cursor.instruction entry first
    (show observe s instructions[7]! = mark initial.pc 7 from
      congrArg (fun p => (⟨p, none, none⟩ : Access)) cursor.pc)
  have ca : AfterCursor initial 8 a := ⟨rfl,cursor.live,cursor.saved,cursor.sp⟩
  have second : (program initial.pc).evalInst instructions[8]! a = b := by
    change (Discv5.Action.ARM64.program initial.pc).evalInst
      (.logicalShift .W64 .ORR (.gpr 19) .xzr .x1 .LSL 0) a = _
    rw [move_gpr]
    change (a.writeReg64 _ _).setPC (a.pc+4#64) = _
    rw [ca.pc,site_edge _ 8 9 _ rfl]
    rfl
  have r8 := ca.instruction entry second (show observe a instructions[8]! = mark initial.pc 8 from rfl)
  have cb : AfterCursor initial 9 b := ⟨rfl,cursor.live,cursor.saved,cursor.sp⟩
  have arg : b.readReg64 (.gpr 19) = event := ev
  have readable : b.mem.canRead (b.readReg64 (.gpr 19) + 16#64) 8 = true := by rw [arg]; exact grant
  have loaded : (program initial.pc).evalInst instructions[9]! b = c := by
    change (Discv5.Action.ARM64.program initial.pc).evalInst
      (.ldr .W64 .X64 false (.gpr 20) (.Offset (.gpr 19) 16#64)) b = _
    rw [load_gpr _ _ _ _ _ readable, arg]
    change (b.writeReg64 (.gpr 20) (s.mem.read64 (event+16#64))).setPC (b.pc+4#64) = _
    rw [count, cb.pc, site_edge _ 9 10 _ rfl]
  have obs : observe b instructions[9]! = ⟨sitePC initial.pc 9,some (event+16#64,8),none⟩ := by
    change (⟨b.pc,some (b.readReg64 (.gpr 19)+16#64,8),none⟩ : Access) = _
    rw [arg,cb.pc]
  have r9 := cb.instruction entry loaded obs
  have cc : AfterCursor initial 10 c := ⟨rfl,cursor.live,cursor.saved,cursor.sp⟩
  have cmp : (program initial.pc).evalInst instructions[10]! c = d := by
    change (c.setPState (compareFlags len 300#64)).setPC (c.pc+4#64) = _
    rw [cc.pc,site_edge _ 10 11 _ rfl]
  have r10 := cc.instruction entry cmp (show observe c instructions[10]! = mark initial.pc 10 from rfl)
  have cd : AfterCursor initial 11 d := ⟨rfl,cursor.live,cursor.saved,cursor.sp⟩
  have branch : (program initial.pc).evalInst instructions[11]! d = guarded initial s len := by
    change (if ConditionHolds .HI (compareFlags len 300#64) then d.setPC (d.pc+104#64)
      else d.setPC (d.pc+4#64)) = d.setPC (sitePC initial.pc (guardTarget len))
    rw [ChallengeFind.ARM64.compare_hi, cd.pc]
    change (if decide (300 < len.toNat) then _ else _) = _
    by_cases high : 300 < len.toNat
    · rw [if_pos (decide_eq_true high),guardTarget,if_pos high,site_edge _ 11 37 _ rfl]
    · rw [if_neg (by simp [high]),guardTarget,if_neg high,site_edge _ 11 12 _ rfl]
  have r11 := cd.instruction entry branch (show observe d instructions[11]! = mark initial.pc 11 from rfl)
  exact ⟨r7.append (r8.append (r9.append (r10.append r11))),
    rfl,cursor.live,cursor.saved,cursor.sp⟩

end Discv5.OnAddNode.ARM64
