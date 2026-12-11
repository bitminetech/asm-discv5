import Proofs.Discv5ShellSendARM64WindowsAPIs

namespace Discv5.ShellSend.ARM64.Windows

open Arm64 Discv5.Baseline
open Discv5.ShellSockaddr.ARM64 (site_advance)

set_option maxRecDepth 5000

theorem reply_low (v : Volatile) (value : BitVec 32) (u : State) :
    ((v.return value u).readReg64 .x0).truncate 32 = value := by
  change (v.upperResult ++ value).setWidth 32 = value
  exact BitVec.setWidth_append_eq_right

theorem addOne_zero (value : BitVec 32) :
    (AddWithCarry32 value 1 false).2.z = (value == 0xffffffff#32) := by
  have low : (AddWithCarry32 value 1 false).1 = 1#32 + value := by
    change ((0#33 + (1#33 + value.zeroExtend 33)).truncate 32) = _
    rw [BitVec.zero_add]
    rw [BitVec.truncate, BitVec.setWidth_add _ _ (by decide)]
    simp
  change ((AddWithCarry32 value 1 false).1 == 0#32) = _
  rw [low]
  by_cases h : value = 0xffffffff#32
  · subst value
    rfl
  have different : 1#32 + value ≠ 0#32 := by
    intro same
    apply h
    have h := congrArg (fun x : BitVec 32 => x - 1#32) same
    dsimp only at h
    rw [BitVec.add_comm, BitVec.add_sub_cancel] at h
    exact h
  rw [show (1#32 + value == 0#32) = false from beq_eq_false_iff_ne.mpr different,
    show (value == 0xffffffff#32) = false from beq_eq_false_iff_ne.mpr h]

theorem accepted_not_error {request count}
    (valid : (Completion.accepted count).Valid .windows request) (bounded : request.payload.length ≤ 1280) :
    reply (.accepted count) ≠ 0xffffffff#32 := by
  intro equal
  change count ≤ request.payload.length at valid
  have eq := congrArg BitVec.toNat equal
  change count % 2^32 = 4294967295 at eq
  rw [Nat.mod_eq_of_lt (by omega : count < 2^32)] at eq
  omega

def statusCmp (base : Address) (u : State) : State :=
  (u.setPState (AddWithCarry32 ((u.readReg64 .x0).truncate 32) 1 false).2).setPC (sitePC base 32)

def statusBranch (base : Address) (u : State) : State :=
  (statusCmp base u).setPC (if (u.readReg64 .x0).truncate 32 = 0xffffffff#32
    then sitePC base 33 else sitePC base 36)

def statusTrace (base : Address) : List Observation :=
  [.ordinary ⟨sitePC base 31, none, none⟩, .ordinary ⟨sitePC base 32, none, none⟩]

theorem retireStatus {sendAPI errorAPI table socket act s u}
    (entry : Entry sendAPI errorAPI table socket act s) (env : Environment) (phase : ErrorState)
    (stable : MemoryFrame s u) (live : u.status = .Running) (pos : u.pc = sitePC s.pc 31) :
    Replay env s.pc (continuation s) sendAPI errorAPI phase u
      (statusTrace s.pc) [] phase (statusBranch s.pc u) := by
  have compare : (program s.pc).evalInst instructions[31]! u = statusCmp s.pc u := by
    change execAddSubImm .W32 .ADDS .xzr .x0 1 false u = _
    have same : (u.readReg .W32 .x0).truncate 32 = (u.readReg64 .x0).truncate 32 := by
      simp [State.readReg, State.readReg32]
    simp only [execAddSubImm, evalAddSub, same]
    change (u.setPState (AddWithCarry32 ((u.readReg64 .x0).truncate 32) 1 false).2).setPC
      (u.pc + 4#64) = statusCmp s.pc u
    rw [pos, show sitePC s.pc 31 + 4#64 = sitePC s.pc 32 from site_advance _ _]
    rfl
  have branch : (program s.pc).evalInst instructions[32]! (statusCmp s.pc u) = statusBranch s.pc u := by
    change (if !(AddWithCarry32 ((u.readReg64 .x0).truncate 32) 1 false).2.z
      then (statusCmp s.pc u).setPC (sitePC s.pc 32 + 16#64)
      else (statusCmp s.pc u).setPC (sitePC s.pc 32 + 4#64)) = _
    rw [addOne_zero, show sitePC s.pc 32 + 4#64 = sitePC s.pc 33 from site_advance _ _, show sitePC s.pc 32 + 16#64 = sitePC s.pc 36 by
      unfold sitePC
      rw [BitVec.add_assoc]
      rfl]
    unfold statusBranch
    by_cases error : (u.readReg64 .x0).truncate 32 = 0xffffffff#32 <;> simp [error]
  have compareStep := retire entry env phase ⟨31, by decide⟩ stable live pos compare
  have branchStep := retire (u := statusCmp s.pc u) entry env phase ⟨32, by decide⟩
    stable live rfl branch
  change Replay env s.pc (continuation s) sendAPI errorAPI phase u
    [.ordinary ⟨u.pc, none, none⟩] [] phase _ at compareStep
  rw [pos] at compareStep
  exact compareStep.append branchStep

end Discv5.ShellSend.ARM64.Windows
