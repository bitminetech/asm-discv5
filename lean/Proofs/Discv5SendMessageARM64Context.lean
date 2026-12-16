import Proofs.Discv5SendMessageARM64Saved
import Proofs.Discv5ChallengeFindARM64Control

namespace Discv5.SendMessage.ARM64

open Arm64 Discv5.Baseline
open Discv5.Bucket.ARM64 (Access stack continuation pushed setupTrace)
open Discv5.Action.ARM64 (move_gpr load_gpr)

set_option maxRecDepth 18000
set_option maxHeartbeats 2400000

def mark (base : Address) (i : Site) : Access := ⟨sitePC base i,none,none⟩

def contextTrace (base work : Address) : List Access :=
  [mark base 7,mark base 8,mark base 9,⟨sitePC base 10,some (work+8,8),none⟩]

def contextState (initial s : State) (state : Address) :=
  let a := (s.writeReg64 (.gpr 28) (s.readReg64 .x0)).setPC (sitePC initial.pc 8)
  let b := (a.writeReg64 (.gpr 19) (s.readReg64 .x1)).setPC (sitePC initial.pc 9)
  let c := (b.writeReg64 (.gpr 20) (s.readReg64 .x2)).setPC (sitePC initial.pc 10)
  (c.writeReg64 (.gpr 23) state).setPC (sitePC initial.pc 11)

theorem context_run {initial s : State} (entry : SaveEntry initial)
    (cursor : AfterCursor initial 7 s) {work state : Address}
    (arg0 : s.readReg64 .x0 = work) (grant : s.mem.canRead (work+8) 8 = true)
    (pointer : s.mem.read64 (work+8) = state) :
    Replay initial.pc (continuation initial) s (contextTrace initial.pc work) (contextState initial s state) ∧
    AfterCursor initial 11 (contextState initial s state) := by
  let a := (s.writeReg64 (.gpr 28) (s.readReg64 .x0)).setPC (sitePC initial.pc 8)
  let b := (a.writeReg64 (.gpr 19) (s.readReg64 .x1)).setPC (sitePC initial.pc 9)
  let c := (b.writeReg64 (.gpr 20) (s.readReg64 .x2)).setPC (sitePC initial.pc 10)
  let d := contextState initial s state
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
  have arg : c.readReg64 (.gpr 28) + 8#64 = work + 8 := congrArg (· + 8) arg0
  have readable : c.mem.canRead (c.readReg64 (.gpr 28) + 8#64) 8 = true := by rw [arg]; exact grant
  have loaded : (program initial.pc).evalInst instructions[10]! c = d := by
    change (Discv5.Action.ARM64.program initial.pc).evalInst
      (.ldr .W64 .X64 false (.gpr 23) (.Offset (.gpr 28) 8#64)) c = _
    rw [load_gpr _ _ _ _ _ readable,arg]
    change (c.writeReg64 (.gpr 23) (s.mem.read64 (work+8))).setPC (c.pc+4#64) = _
    rw [pointer,cc.pc,site_edge _ 10 11 _ rfl]
    rfl
  have obs : observe c instructions[10]! = ⟨sitePC initial.pc 10,some (work+8,8),none⟩ := by
    change (⟨c.pc,some (c.readReg64 (.gpr 28)+8#64,8),none⟩ : Access) = _
    rw [arg,cc.pc]
  have r10 := cc.instruction entry loaded obs
  exact ⟨r7.append (r8.append (r9.append r10)),rfl,cursor.live,cursor.saved,cursor.sp⟩

end Discv5.SendMessage.ARM64
