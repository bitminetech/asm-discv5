import Proofs.Discv5RequestsResendARM64Marker

namespace Discv5.RequestsResend.ARM64
open Arm64 Discv5.Baseline
open Discv5.Bucket.ARM64 (Access continuation add_imm)
open Discv5.Action.ARM64 (move_gpr)

set_option maxRecDepth 38000
set_option maxHeartbeats 4000000

open Discv5.Model.Closer.ARM64 (compareFlags)

def selfTarget (slot peer : Address) : Site := if (slot == peer) then 45 else 18
def selfTrace (base : Address) := [mark base 16,mark base 17]
def selfState (base slot peer : Address) (s : State) :=
  (s.setPState (compareFlags slot peer)).setPC (sitePC base (selfTarget slot peer))

theorem self_run {initial s : State} {slot peer : Address} (entry : SaveEntry initial)
    (cur : Cursor initial 16 s) (arg : s.readReg64 (.gpr 20) = slot) (orig : s.readReg64 (.gpr 19) = peer) :
    Replay initial.pc (continuation initial) s (selfTrace initial.pc) (selfState initial.pc slot peer s) ∧
      Cursor initial (selfTarget slot peer) (selfState initial.pc slot peer s) := by
  let t := (s.setPState (compareFlags slot peer)).setPC (sitePC initial.pc 17)
  have effect : (program initial.pc).evalInst instructions[16]! s = t := by
    change (Discv5.Action.ARM64.program initial.pc).evalInst
      (.addSubShift .W64 .SUBS .xzr (.gpr 20) (.gpr 19) .LSL 0) s = _
    rw [Discv5.Action.ARM64.compare_gpr,arg,orig]
    change (s.setPState _).setPC (s.pc+4#64) = _
    rw [cur.pc,site_edge _ 16 17 _ rfl]
  have a := retire_at entry 16 cur.image cur.live cur.pc effect
  change Replay _ _ _ [⟨s.pc,none,none⟩] _ at a
  rw [cur.pc] at a
  have test : t.pstate.z = (slot == peer) := by
    change ((AddWithCarry64 slot (~~~peer) true).1 == 0#64) = _
    rw [sub_exact,Bool.eq_iff_iff,beq_iff_eq,beq_iff_eq,BitVec.sub_eq_iff_eq_add,BitVec.zero_add]
  have jump : (program initial.pc).evalInst instructions[17]! t = (selfState initial.pc slot peer s) := by
    change (if t.pstate.z then t.setPC (sitePC initial.pc 17 + 112)
      else t.setPC (sitePC initial.pc 17 + 4#64)) = t.setPC (sitePC initial.pc (selfTarget slot peer))
    rw [test,site_edge _ 17 45 _ rfl,site_edge _ 17 18 _ rfl,selfTarget]
    split <;> rfl
  have path := retire_at (current := t) entry 17 cur.image cur.live rfl jump
  exact ⟨a.append path,rfl,cur.live,cur.image⟩

def nodeResultTarget (answer : Address) : Site := if (answer == 0#64) then 45 else 26
def nodeResultTrace (base : Address) := [mark base 25]
def nodeResultState (base answer : Address) (s : State) :=
  s.setPC (sitePC base (nodeResultTarget answer))

theorem nodeResult_run {initial s : State} {answer : Address} (entry : SaveEntry initial)
    (cur : Cursor initial 25 s) (arg : s.readReg64 (.gpr 0) = answer) :
    Replay initial.pc (continuation initial) s (nodeResultTrace initial.pc) (nodeResultState initial.pc answer s) ∧
      Cursor initial (nodeResultTarget answer) (nodeResultState initial.pc answer s) := by
  let t := s
  have test : (s.readReg64 (.gpr 0) == 0#64) = (answer == 0#64) := by rw [arg]
  have jump : (program initial.pc).evalInst instructions[25]! t = (nodeResultState initial.pc answer s) := by
    change (if s.readReg64 (.gpr 0) == 0#64 then t.setPC (s.pc + 80)
      else t.setPC (s.pc + 4#64)) = t.setPC (sitePC initial.pc (nodeResultTarget answer))
    rw [test,cur.pc,site_edge _ 25 45 _ rfl,site_edge _ 25 26 _ rfl,nodeResultTarget]
    split <;> rfl
  have path := retire_at (current := t) entry 25 cur.image cur.live cur.pc jump
  change Replay _ _ _ [⟨s.pc,none,none⟩] _ at path
  rw [cur.pc] at path
  exact ⟨path,rfl,cur.live,cur.image⟩

def endpointResultTarget (answer : Address) : Site := if (answer == 0#64) then 45 else 31
def endpointResultTrace (base : Address) := [mark base 30]
def endpointResultState (base answer : Address) (s : State) :=
  s.setPC (sitePC base (endpointResultTarget answer))

theorem endpointResult_run {initial s : State} {answer : Address} (entry : SaveEntry initial)
    (cur : Cursor initial 30 s) (arg : s.readReg64 (.gpr 0) = answer) :
    Replay initial.pc (continuation initial) s (endpointResultTrace initial.pc) (endpointResultState initial.pc answer s) ∧
      Cursor initial (endpointResultTarget answer) (endpointResultState initial.pc answer s) := by
  let t := s
  have test : (s.readReg64 (.gpr 0) == 0#64) = (answer == 0#64) := by rw [arg]
  have jump : (program initial.pc).evalInst instructions[30]! t = (endpointResultState initial.pc answer s) := by
    change (if s.readReg64 (.gpr 0) == 0#64 then t.setPC (s.pc + 60)
      else t.setPC (s.pc + 4#64)) = t.setPC (sitePC initial.pc (endpointResultTarget answer))
    rw [test,cur.pc,site_edge _ 30 45 _ rfl,site_edge _ 30 31 _ rfl,endpointResultTarget]
    split <;> rfl
  have path := retire_at (current := t) entry 30 cur.image cur.live cur.pc jump
  change Replay _ _ _ [⟨s.pc,none,none⟩] _ at path
  rw [cur.pc] at path
  exact ⟨path,rfl,cur.live,cur.image⟩

end Discv5.RequestsResend.ARM64
