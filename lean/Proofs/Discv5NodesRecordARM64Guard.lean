import Proofs.Discv5NodesRecordARM64Saved
import Proofs.Discv5ChallengeFindARM64Control

namespace Discv5.NodesRecord.ARM64

open Arm64 Discv5.Baseline
open Discv5.Bucket.ARM64 (Access stack continuation pushed setupTrace)
open Discv5.Model.Closer.ARM64 (compareFlags)
open Discv5.Action.ARM64 (move_gpr load_gpr)

set_option maxRecDepth 18000
set_option maxHeartbeats 2400000

def mark (base : Address) (i : Site) : Access := ⟨sitePC base i,none,none⟩

def guardTrace (initial : State) (item : Address) : List Access :=
  [mark initial.pc 7,mark initial.pc 8,mark initial.pc 9,mark initial.pc 10,
    ⟨sitePC initial.pc 11,some (item,8),none⟩,mark initial.pc 12,mark initial.pc 13]

def guardTarget (kind : Address) : Site := if kind ≠ 2#64 then 112 else 14

def guarded (initial s : State) (kind : Address) : State :=
  let a := s.writeReg64 (.gpr 28) (s.readReg64 .x0)
  let b := a.writeReg64 (.gpr 19) (s.readReg64 .x1)
  let c := b.writeReg64 (.gpr 20) (s.readReg64 .x2)
  let d := c.writeReg64 (.gpr 21) (s.readReg64 .x3)
  let e := d.writeReg64 (.gpr 9) kind
  (e.setPState (compareFlags kind 2#64)).setPC (sitePC initial.pc (guardTarget kind))

theorem guard_run {initial s : State} (entry : SaveEntry initial)
    (cursor : AfterCursor initial 7 s) {item kind : Address}
    (ev : s.readReg64 .x1 = item) (grant : s.mem.canRead item 8 = true)
    (tag : s.mem.read64 item = kind) :
    Replay initial.pc (continuation initial) s (guardTrace initial item) (guarded initial s kind) ∧
    AfterCursor initial (guardTarget kind) (guarded initial s kind) := by
  let a := (s.writeReg64 (.gpr 28) (s.readReg64 .x0)).setPC (sitePC initial.pc 8)
  let b := (a.writeReg64 (.gpr 19) (s.readReg64 .x1)).setPC (sitePC initial.pc 9)
  let c := (b.writeReg64 (.gpr 20) (s.readReg64 .x2)).setPC (sitePC initial.pc 10)
  let d := (c.writeReg64 (.gpr 21) (s.readReg64 .x3)).setPC (sitePC initial.pc 11)
  let e := (d.writeReg64 (.gpr 9) kind).setPC (sitePC initial.pc 12)
  let f := (e.setPState (compareFlags kind 2#64)).setPC (sitePC initial.pc 13)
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
  have mv9 : (program initial.pc).evalInst instructions[9]! b = c := by
    change (Discv5.Action.ARM64.program initial.pc).evalInst
      (.logicalShift .W64 .ORR (.gpr 20) .xzr .x2 .LSL 0) b = _
    rw [move_gpr]
    change (b.writeReg64 _ _).setPC (b.pc+4#64) = _
    rw [cb.pc,site_edge _ 9 10 _ rfl]
    rfl
  have r9 := cb.instruction entry mv9 (show observe b instructions[9]! = mark initial.pc 9 from rfl)
  have cc : AfterCursor initial 10 c := ⟨rfl,cursor.live,cursor.saved,cursor.sp⟩
  have mv10 : (program initial.pc).evalInst instructions[10]! c = d := by
    change (Discv5.Action.ARM64.program initial.pc).evalInst
      (.logicalShift .W64 .ORR (.gpr 21) .xzr .x3 .LSL 0) c = _
    rw [move_gpr]
    change (c.writeReg64 _ _).setPC (c.pc+4#64) = _
    rw [cc.pc,site_edge _ 10 11 _ rfl]
    rfl
  have r10 := cc.instruction entry mv10 (show observe c instructions[10]! = mark initial.pc 10 from rfl)
  have cd : AfterCursor initial 11 d := ⟨rfl,cursor.live,cursor.saved,cursor.sp⟩
  have arg : d.readReg64 (.gpr 19) + 0#64 = item := by rw [BitVec.add_zero]; exact ev
  have readable : d.mem.canRead (d.readReg64 (.gpr 19) + 0#64) 8 = true := by rw [arg]; exact grant
  have loaded : (program initial.pc).evalInst instructions[11]! d = e := by
    change (Discv5.Action.ARM64.program initial.pc).evalInst
      (.ldr .W64 .X64 false (.gpr 9) (.Offset (.gpr 19) 0#64)) d = _
    rw [load_gpr _ _ _ _ _ readable, arg]
    change (d.writeReg64 (.gpr 9) (s.mem.read64 item)).setPC (d.pc+4#64) = _
    rw [tag, cd.pc, site_edge _ 11 12 _ rfl]
  have obs : observe d instructions[11]! = ⟨sitePC initial.pc 11,some (item,8),none⟩ := by
    change (⟨d.pc,some (d.readReg64 (.gpr 19)+0#64,8),none⟩ : Access) = _
    rw [arg,cd.pc]
  have r11 := cd.instruction entry loaded obs
  have ce : AfterCursor initial 12 e := ⟨rfl,cursor.live,cursor.saved,cursor.sp⟩
  have cmp : (program initial.pc).evalInst instructions[12]! e = f := by
    change (e.setPState (compareFlags kind 2#64)).setPC (e.pc+4#64) = _
    rw [ce.pc,site_edge _ 12 13 _ rfl]
  have r12 := ce.instruction entry cmp (show observe e instructions[12]! = mark initial.pc 12 from rfl)
  have cf : AfterCursor initial 13 f := ⟨rfl,cursor.live,cursor.saved,cursor.sp⟩
  have branch : (program initial.pc).evalInst instructions[13]! f = guarded initial s kind := by
    change (if !(ConditionHolds .EQ (compareFlags kind 2#64)) then f.setPC (f.pc+396#64)
      else f.setPC (f.pc+4#64)) = f.setPC (sitePC initial.pc (guardTarget kind))
    change (if !(compareFlags kind 2#64).z then _ else _) = _
    rw [Discv5.Model.Closer.ARM64.compare_zero, cf.pc]
    by_cases eq : kind = 2#64
    · rw [guardTarget,if_neg (by simp [eq]),if_neg (by simp [eq]),site_edge _ 13 14 _ rfl]
    · rw [guardTarget,if_pos eq,if_pos (by simp [eq]),site_edge _ 13 112 _ rfl]
  have r13 := cf.instruction entry branch (show observe f instructions[13]! = mark initial.pc 13 from rfl)
  exact ⟨r7.append (r8.append (r9.append (r10.append (r11.append (r12.append r13))))),
    rfl,cursor.live,cursor.saved,cursor.sp⟩

end Discv5.NodesRecord.ARM64
