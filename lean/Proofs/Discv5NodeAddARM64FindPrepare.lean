import Proofs.Discv5NodeAddARM64Self

namespace Discv5.NodeAdd.ARM64
open Arm64 Discv5.Baseline
open Discv5.LogDistance.ARM64 (readNodeId)
open Discv5.Model.NodeCount.ARM64 (writeAt write_same write_other)

set_option maxRecDepth 9500
set_option maxHeartbeats 2100000

def afterSelfTest (initial s : State) : State :=
  let a := writeAt s 9 (s.readReg64 .x0) (sitePC initial.pc 20)
  let b := writeAt a 0 0#64 (sitePC initial.pc 21)
  b.setPC (sitePC initial.pc (if s.readReg64 .x0 = 0#64 then 22 else 104))

theorem self_test {initial s : State} (entry : Entry initial enr) (phase : SelfPhase initial s enr) :
    Replay initial.pc (continuation initial) s ([19,20,21].map (marked initial)) (afterSelfTest initial s) ∧
      Cursor initial (if s.readReg64 .x0 = 0#64 then 22 else 104) (afterSelfTest initial s) := by
  let a := writeAt s 9 (s.readReg64 .x0) (sitePC initial.pc 20)
  let b := writeAt a 0 0#64 (sitePC initial.pc 21)
  obtain ⟨first,ca⟩ := phase.cursor.move (j:=20) entry 9 0 (by decide) rfl (by decide)
  obtain ⟨second,cb⟩ := ca.literal (j:=21) entry 0 0 (by decide) rfl (by decide)
  obtain ⟨last,done⟩ := Cursor.nonzeroBranch (s:=b) (yes:=104) (no:=22) entry cb 9 332#64 rfl (by decide) (by decide)
  have condition : b.readReg64 (.gpr 9) = s.readReg64 .x0 := by
    unfold b
    rw [write_other _ 0 9 _ _ (by decide)]
    exact write_same s 9 (s.readReg64 .x0) _ (by decide)
  rw [condition] at last done
  exact ⟨first.append (second.append last),done⟩

theorem reject_self {initial s : State} (entry : Entry initial enr) (phase : SelfPhase initial s enr)
    (localNode : (view initial).localId = readNodeId initial.mem (enrBase initial)) :
    ∃ t events, Replay initial.pc (continuation initial) s events t ∧ t.pc=continuation initial ∧
      t.status=.Running ∧ t.readReg64 .x0=0#64 ∧ StackFrame initial t.mem ∧ t.sp=initial.sp ∧
      (∀ r : BitVec 5, 19≤r.toNat → r.toNat≤30 → t.readReg64 (.gpr r)=initial.readReg64 (.gpr r)) := by
  have hit : s.readReg64 .x0 ≠ 0#64 := by
    rw [phase.result,phase.identityStable,if_pos localNode]
    decide
  obtain ⟨checking,cursor⟩ := self_test entry phase
  rw [if_neg hit] at cursor
  have saved : AfterCursor initial 104 (afterSelfTest initial s) :=
    ⟨cursor.pc,cursor.running,phase.saved,phase.sp⟩
  obtain ⟨t,tail,pc,sp,live,memory,result,abi,_,_⟩ := finish entry saved
  exact ⟨t,_,checking.append tail,pc,live,result,memory.symm ▸ phase.frame,sp,abi⟩

def findLinked (initial s : State) : State :=
  let stage := afterSelfTest initial s
  let a := writeAt stage 0 (scratchBase initial) (sitePC initial.pc 23)
  let b := writeAt a 1 (enrBase initial) (sitePC initial.pc 24)
  linked initial b 24 (childPC initial.pc .find)

theorem find_setup {initial s : State} (entry : Entry initial enr) (phase : SelfPhase initial s enr)
    (foreign : (view initial).localId ≠ readNodeId initial.mem (enrBase initial)) :
    Replay initial.pc (continuation initial) s ([19,20,21,22,23,24].map (marked initial)) (findLinked initial s) := by
  have result : s.readReg64 .x0 = 0#64 := by
    rw [phase.result,phase.identityStable,if_neg foreign]
    rfl
  obtain ⟨test,reached⟩ := self_test entry phase
  rw [if_pos result] at reached
  obtain ⟨first,ca⟩ := reached.move (j:=23) entry 0 28 (by decide) rfl (by decide)
  have context : (afterSelfTest initial s).readReg64 (.gpr 28) = scratchBase initial := rfl.trans phase.header
  rw [context] at first ca
  obtain ⟨second,cb⟩ := ca.move (j:=24) entry 1 19 (by decide) rfl (by decide)
  have needle : (writeAt (afterSelfTest initial s) 0 (scratchBase initial) (sitePC initial.pc 23)).readReg64
      (.gpr 19) = enrBase initial := rfl.trans phase.enrPointer
  rw [needle] at second cb
  have target := (call_destination initial.pc (i:=24) (callee:=.find) (delta:=-960#64) (by decide)).2.2
  exact test.append (first.append (second.append (cb.link entry (-960#64) _ rfl target)))

end Discv5.NodeAdd.ARM64
