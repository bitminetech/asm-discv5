import Proofs.Discv5PacketEncodeARM64Branch

namespace Discv5.PacketEncode.ARM64
open Arm64

set_option maxHeartbeats 2500000
set_option maxRecDepth 30000

variable {base : Addr} {p : Children} {calls : CallWords} {s : State}

def flagSite (flag : Addr) : Site :=
  if flag = 0#64 then 27 else if flag = 1#64 then 27 else if flag ≠ 2#64 then 148 else 23

def challengeLength (s : State) : State :=
  (s.writeReg64 (.gpr 9) 24#64).advancePC

def flagState (base : Addr) (s : State) :=
  let a := selected s (s.readReg64 (.gpr 24)) 0 (sitePC base 18)
  let b := challengeLength a
  let c := selected b (s.readReg64 (.gpr 24)) 1 (sitePC base 21)
  if s.readReg64 (.gpr 24) = 0#64 then selected s (s.readReg64 (.gpr 24)) 0 (sitePC base 27)
  else if s.readReg64 (.gpr 24) = 1#64 then selected b (s.readReg64 (.gpr 24)) 1 (sitePC base 27)
  else selected c (s.readReg64 (.gpr 24)) 2 (sitePC base (if s.readReg64 (.gpr 24) ≠ 2#64 then 148 else 23))

def flagTrace (base : Addr) (s : State) :=
  let a := selected s (s.readReg64 (.gpr 24)) 0 (sitePC base 18)
  let b := challengeLength a
  let c := selected b (s.readReg64 (.gpr 24)) 1 (sitePC base 21)
  let first := compareTrace s 24 0 .EQ 40
  let second := [(a,.moveWide .W64 .MOVZ (.gpr 9) 24 0)] ++ compareTrace b 24 1 .EQ 28
  if s.readReg64 (.gpr 24) = 0#64 then first else if s.readReg64 (.gpr 24) = 1#64 then first ++ second
  else first ++ (second ++ compareTrace c 24 2 .NE 504)

theorem flag_path (rel : Relocations base p calls) (start : Cursor base calls 16 s) :
    Path base calls s (flagTrace base s) (flagState base s) ∧
    Cursor base calls (flagSite (s.readReg64 (.gpr 24))) (flagState base s) := by
  let a := selected s (s.readReg64 (.gpr 24)) 0 (sitePC base 18)
  let b := challengeLength a
  let c := selected b (s.readReg64 (.gpr 24)) 1 (sitePC base 21)
  unfold flagTrace flagState flagSite
  dsimp only
  by_cases ordinary : s.readReg64 (.gpr 24) = 0#64
  · simp only [if_pos ordinary]
    exact compare_branch rel start 17 27 24 0 .EQ 40 true rfl rfl
      (by rw [is_equal]; exact decide_eq_true ordinary) rfl rfl
  simp only [if_neg ordinary]
  have first := compare_branch rel start 17 18 24 0 .EQ 40 false rfl rfl
      (by rw [is_equal]; exact decide_eq_false ordinary) rfl rfl
  have ca : Cursor base calls 18 a := first.2
  have cb : Cursor base calls 19 b := by
    refine ⟨ca.live,?_,ca.image⟩
    change a.pc + 4#64 = _
    rw [ca.pc,sitePC,BitVec.add_assoc]
    rfl
  have li : Path base calls a [(a,.moveWide .W64 .MOVZ (.gpr 9) 24 0)] b := by
    exact ca.more rel rfl rfl (.done _)
  by_cases challenge : s.readReg64 (.gpr 24) = 1#64
  · simp only [if_pos challenge]
    have second := compare_branch rel cb 20 27 24 1 .EQ 28 true rfl rfl
      (by rw [is_equal]; exact decide_eq_true challenge) rfl rfl
    exact ⟨first.1.append (li.append second.1),second.2⟩
  simp only [if_neg challenge]
  have second := compare_branch rel cb 20 21 24 1 .EQ 28 false rfl rfl
      (by rw [is_equal]; exact decide_eq_false challenge) rfl rfl
  have cc : Cursor base calls 21 c := second.2
  by_cases bad : s.readReg64 (.gpr 24) ≠ 2#64
  · simp only [if_pos bad]
    have last := compare_branch rel cc 22 148 24 2 .NE 504 true rfl rfl
      (by rw [is_different]; exact decide_eq_true bad) rfl rfl
    exact ⟨first.1.append ((li.append second.1).append last.1),last.2⟩
  · simp only [if_neg bad]
    have last := compare_branch rel cc 22 23 24 2 .NE 504 false rfl rfl
      (by rw [is_different]; exact decide_eq_false bad) rfl rfl
    exact ⟨first.1.append ((li.append second.1).append last.1),last.2⟩

theorem flag_result (base : Addr) (s : State) :
    let t := flagState base s
    t.readReg64 (.gpr 24) = s.readReg64 (.gpr 24) ∧
    t.readReg64 (.gpr 9) = (if s.readReg64 (.gpr 24) = 0#64 then s.readReg64 (.gpr 9) else 24#64) ∧
    t.readReg64 (.gpr 19) = s.readReg64 (.gpr 19) ∧ t.sp = s.sp ∧ t.mem = s.mem := by
  dsimp only [flagState]
  by_cases h : s.readReg64 (.gpr 24) = 0#64
  · simp only [if_pos h]
    exact ⟨rfl,rfl,rfl,rfl,rfl⟩
  · simp only [if_neg h]
    split <;> exact ⟨rfl,rfl,rfl,rfl,rfl⟩

end Discv5.PacketEncode.ARM64
