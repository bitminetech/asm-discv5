import Proofs.Discv5ShellReceiveX86_64LinuxPoll

namespace Discv5.ShellReceive.X86_64.Linux

open X86 Discv5.Baseline

set_option maxRecDepth 4096
set_option maxHeartbeats 1700000
set_option linter.unusedSimpArgs false

def errorFloor : Val := -4095
def compareNativeStatus : Instr := ⟨.bin .cmp .q (.reg .rax) (.imm errorFloor), 6⟩

theorem sub_carry (left right : Val) (flags : Flags) :
    (Flags.sub .q left right flags).cf = decide (left.toNat < right.toNat) := by
  have mask (x : Val) : x &&& 0xffffffffffffffff#64 = x := BitVec.and_allOnes
  simp [Flags.sub, Flags.subCF, Value.uval, Value.trunc, Size.mask, mask]

theorem jae_sub (left right : Val) (flags : Flags) :
    Cc.ae.eval (Flags.sub .q left right flags) = decide (right.toNat ≤ left.toNat) := by
  change (!(Flags.sub .q left right flags).cf) = _
  rw [sub_carry]
  by_cases yes : right.toNat ≤ left.toNat
  · simp [yes, show ¬ left.toNat < right.toNat by omega]
  · simp [yes, show left.toNat < right.toNat by omega]

theorem compare_status (s : Cpu) (live : s.ms = none) :
    step compareNativeStatus s = {s with
      rip := s.rip + 6
      flags := Flags.sub .q s.regs.rax errorFloor s.flags} := by
  have mask (x : Val) : x &&& 0xffffffffffffffff#64 = x := BitVec.and_allOnes
  simp [compareNativeStatus, step, Cpu.stopped, live, wellFormed2, Operand.isMem, Cpu.getReg, Cpu.readOperand,
    Cpu.setFlags, Cpu.setRip, Regs.get, Value.trunc, Size.mask, mask, errorFloor]

theorem conditional_step {g table socket deadline s u} (e : Entry g table socket deadline s)
    (i yes no : Slot) (cc : Cc) (disp : Val) (length : Nat)
    (sem : instruction i = .user ⟨.jcc cc disp, length⟩)
    (onTrue : pcAt s.rip i + BitVec.ofNat 64 length + disp = pcAt s.rip yes)
    (onFalse : pcAt s.rip i + BitVec.ofNat 64 length = pcAt s.rip no)
    (pc : u.rip = pcAt s.rip i) (live : u.ms = none) (stable : Frame s u) :
    Replay s.rip (continuation s) s.regs.rsp u [.user (observe u ⟨.jcc cc disp, length⟩)] []
      {u with rip := if cc.eval u.flags then pcAt s.rip yes else pcAt s.rip no} := by
  apply ordinary_step e i _ sem live stable pc
  have canon (_ : cc.eval u.flags = true) : canonical (u.rip + BitVec.ofNat 64 length + disp) = true := by
    rw [pc, onTrue]
    exact (e.codeGrant _ (.inl (inText e.codeValid yes))).2
  rw [step_jcc cc disp live canon, pc]
  by_cases cond : cc.eval u.flags
  · simp only [cond, if_true, onTrue]
  · simp only [cond, Bool.false_eq_true, if_false, onFalse]

def pollStatusBranch : Instr := ⟨.jcc .ae 166, 6⟩
def pollStatusAfter (u : Cpu) : Cpu := step compareNativeStatus u
def dispatchPollStatus (u : Cpu) : Cpu := step pollStatusBranch (pollStatusAfter u)

theorem poll_status_route {g table socket deadline s u} (e : Entry g table socket deadline s)
    (pc : u.rip = pcAt s.rip ⟨33, by decide⟩) (live : u.ms = none) (stable : Frame s u) :
    let t := pollStatusAfter u
    let v := {t with rip := (if errorFloor.toNat ≤ u.regs.rax.toNat then pcAt s.rip ⟨75, by decide⟩ else pcAt s.rip ⟨35, by decide⟩)}
    Replay s.rip (continuation s) s.regs.rsp u
      [.user (observe u compareNativeStatus), .user (observe t pollStatusBranch)] [] v ∧
      v.mem = u.mem ∧ v.regs = u.regs ∧ v.ms = none ∧ v.flags.df = u.flags.df ∧
      TraceWithin s [.user (observe u compareNativeStatus), .user (observe t pollStatusBranch)] := by
  have a : pollStatusAfter u = {u with
      rip := pcAt s.rip ⟨34, by decide⟩
      flags := Flags.sub .q u.regs.rax errorFloor u.flags} := by
    rw [pollStatusAfter, compare_status u live, pc]
    simp [pcAt, offsets, BitVec.add_assoc]
  have runA : Replay s.rip (continuation s) s.regs.rsp u [.user (observe u compareNativeStatus)] [] (pollStatusAfter u) :=
    ordinary_step e ⟨33, by decide⟩ _ rfl live stable pc rfl
  have runB := conditional_step e (u := pollStatusAfter u) ⟨34, by decide⟩
    ⟨75, by decide⟩ ⟨35, by decide⟩ .ae 166 6 rfl
    (by simp [pcAt, offsets, BitVec.add_assoc]) (by simp [pcAt, offsets, BitVec.add_assoc])
    (by rw [a]) (by simpa [a]) (by simpa [Frame, a] using stable)
  refine ⟨?_, ?_⟩
  · have selected : Cc.ae.eval (pollStatusAfter u).flags = decide (errorFloor.toNat ≤ u.regs.rax.toNat) := by
      rw [a]
      exact jae_sub _ _ _
    rw [selected] at runB
    simpa [pollStatusBranch] using runA.append runB
  · refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · simp [a]
    · simp [a]
    · simp [a, live]
    · simp [a, Flags.sub, Flags.fromResult]
    · intro obs listed
      simp only [List.mem_cons, List.not_mem_nil, or_false] at listed
      rcases listed with rfl | rfl
      · exact ⟨parent_fetch_within (length := 6) e pc (by decide), AccessWithin.noData rfl rfl⟩
      · have atBranch : (pollStatusAfter u).rip = pcAt s.rip ⟨34, by decide⟩ := by rw [a]
        exact ⟨parent_fetch_within (length := 6) e atBranch (by decide), AccessWithin.noData rfl rfl⟩

theorem failed_is_negative (errno : UInt32) (valid : validError .linux errno) :
    errorFloor.toNat ≤ (-(BitVec.ofNat 64 errno.toNat) : Val).toNat := by
  have nonzero := valid.1
  have h := valid.2
  change errno.toNat ≤ 4095 at h
  have n : (BitVec.ofNat 64 errno.toNat).toNat = errno.toNat :=
    Nat.mod_eq_of_lt (by omega)
  have positive : 0#64 < BitVec.ofNat 64 errno.toNat := by
    rw [BitVec.lt_def, n]
    exact nonzero
  rw [BitVec.toNat_neg_of_pos positive, n]
  change 18446744073709547521 ≤ 2^64 - errno.toNat
  omega

def pollClearError : Instr := ⟨.bin .xor .d (.reg .r13) (.reg .r13), 3⟩
def testPollReady : Instr := ⟨.bin .test .q (.reg .rax) (.reg .rax), 3⟩
def branchPollReady : Instr := ⟨.jcc .ne 31, 2⟩
def testPollElapsed : Instr := ⟨.bin .test .q (.reg .r14) (.reg .r14), 3⟩
def branchPollElapsed : Instr := ⟨.jcc .e 155, 6⟩

def pollErrorCleared (u : Cpu) : Cpu := step pollClearError u
def pollReadyTested (u : Cpu) : Cpu := step testPollReady (pollErrorCleared u)
def pollReadyTarget (s u : Cpu) : Cpu := {(pollReadyTested u) with
  rip := (if u.regs.rax = 0 then pcAt s.rip ⟨38, by decide⟩ else pcAt s.rip ⟨46, by decide⟩)}
def pollElapsedTested (s u : Cpu) : Cpu := step testPollElapsed (pollReadyTarget s u)
def pollElapsedTarget (s u : Cpu) : Cpu := {(pollElapsedTested s u) with
  rip := (if u.regs.r14 = 0 then pcAt s.rip ⟨77, by decide⟩ else pcAt s.rip ⟨40, by decide⟩)}
def dispatchPollSuccess (s u : Cpu) : Cpu :=
  if u.regs.rax = 0 then pollElapsedTarget s u else pollReadyTarget s u

def pollSuccessTrace (s u : Cpu) : List Observation :=
  [.user (observe u pollClearError), .user (observe (pollErrorCleared u) testPollReady),
    .user (observe (pollReadyTested u) branchPollReady)] ++
  (if u.regs.rax = 0 then [.user (observe (pollReadyTarget s u) testPollElapsed),
    .user (observe (pollElapsedTested s u) branchPollElapsed)] else [])

theorem poll_success_route {g table socket deadline s u} (e : Entry g table socket deadline s)
    (pc : u.rip = pcAt s.rip ⟨35, by decide⟩) (live : u.ms = none) (stable : Frame s u) :
    let v := dispatchPollSuccess s u
    Replay s.rip (continuation s) s.regs.rsp u (pollSuccessTrace s u) [] v ∧
      v.rip = (if u.regs.rax = 0 then
        (if u.regs.r14 = 0 then pcAt s.rip ⟨77, by decide⟩ else pcAt s.rip ⟨40, by decide⟩)
        else pcAt s.rip ⟨46, by decide⟩) ∧
      v.mem = u.mem ∧ v.regs = {u.regs with r13 := 0} ∧ v.ms = none ∧ v.flags.df = u.flags.df ∧
      TraceWithin s (pollSuccessTrace s u) := by
  have clear : (pollErrorCleared u).rip = pcAt s.rip ⟨36, by decide⟩ ∧
      (pollErrorCleared u).ms = none ∧ (pollErrorCleared u).mem = u.mem ∧
      (pollErrorCleared u).regs = {u.regs with r13 := 0} ∧ (pollErrorCleared u).flags.df = u.flags.df := by
    simp [pollErrorCleared, pollClearError, step, wellFormed2, Operand.isMem, Cpu.stopped, live,
      Cpu.getReg, Cpu.setReg, Cpu.setRip, Cpu.setFlags, Cpu.readOperand, Cpu.writeOperand, Regs.get,
      Regs.set, Value.writeView, Value.trunc, Flags.logic, Flags.fromResult, pc, pcAt, offsets,
      BitVec.add_assoc]
  obtain ⟨ap, al, am, ag, af⟩ := clear
  have full (x : Val) : x &&& 0xffffffffffffffff#64 = x := BitVec.and_allOnes
  have test : (pollReadyTested u).rip = pcAt s.rip ⟨37, by decide⟩ ∧
      (pollReadyTested u).ms = none ∧ (pollReadyTested u).mem = u.mem ∧
      (pollReadyTested u).regs = {u.regs with r13 := 0} ∧ (pollReadyTested u).flags.df = u.flags.df ∧
      (pollReadyTested u).flags.zf = decide (u.regs.rax = 0) := by
    simp [pollReadyTested, testPollReady, step, wellFormed2, Operand.isMem, Cpu.stopped,
      Cpu.getReg, Cpu.setReg, Cpu.setRip, Cpu.setFlags, Cpu.readOperand, Regs.get,
      Value.trunc, Size.mask, full, Flags.logic, Flags.fromResult, Value.isZero, Bool.beq_eq_decide_eq,
      ap, al, am, ag, af, pcAt, offsets, BitVec.add_assoc]
  obtain ⟨bp, bl, bm, bg, bf, bz⟩ := test
  have runA : Replay s.rip (continuation s) s.regs.rsp u [.user (observe u pollClearError)] [] (pollErrorCleared u) :=
    ordinary_step e ⟨35, by decide⟩ _ rfl live stable pc rfl
  have runB : Replay s.rip (continuation s) s.regs.rsp (pollErrorCleared u)
      [.user (observe (pollErrorCleared u) testPollReady)] [] (pollReadyTested u) :=
    ordinary_step e ⟨36, by decide⟩ _ rfl al (by simpa [Frame, am] using stable) ap rfl
  have rawC := conditional_step e (u := pollReadyTested u) ⟨37, by decide⟩ ⟨46, by decide⟩
    ⟨38, by decide⟩ .ne 31 2 rfl (by simp [pcAt, offsets, BitVec.add_assoc])
    (by simp [pcAt, offsets, BitVec.add_assoc]) bp bl (by simpa [Frame, bm] using stable)
  have readySel : Cc.ne.eval (pollReadyTested u).flags = !decide (u.regs.rax = 0) := by
    change (!(pollReadyTested u).flags.zf) = _
    rw [bz]
  rw [readySel] at rawC
  have runC : Replay s.rip (continuation s) s.regs.rsp (pollReadyTested u)
      [.user (observe (pollReadyTested u) branchPollReady)] [] (pollReadyTarget s u) := by
    by_cases zero : u.regs.rax = 0 <;> simpa [pollReadyTarget, branchPollReady, zero] using rawC
  have ready := runA.append (runB.append runC)
  have head : TraceWithin s [.user (observe u pollClearError),
      .user (observe (pollErrorCleared u) testPollReady), .user (observe (pollReadyTested u) branchPollReady)] := by
    intro obs listed
    simp only [List.mem_cons, List.not_mem_nil, or_false] at listed
    rcases listed with rfl | rfl | rfl
    · exact ⟨parent_fetch_within (length := 3) e pc (by decide), AccessWithin.noData rfl rfl⟩
    · exact ⟨parent_fetch_within (length := 3) e ap (by decide), AccessWithin.noData rfl rfl⟩
    · exact ⟨parent_fetch_within (length := 2) e bp (by decide), AccessWithin.noData rfl rfl⟩
  by_cases zero : u.regs.rax = 0#64
  · have elapsed : (pollElapsedTested s u).rip = pcAt s.rip ⟨39, by decide⟩ ∧
      (pollElapsedTested s u).ms = none ∧ (pollElapsedTested s u).mem = u.mem ∧
      (pollElapsedTested s u).regs = {u.regs with r13 := 0} ∧ (pollElapsedTested s u).flags.df = u.flags.df ∧
      (pollElapsedTested s u).flags.zf = decide (u.regs.r14 = 0) := by
      simp [pollElapsedTested, pollReadyTarget, testPollElapsed, step, wellFormed2, Operand.isMem, Cpu.stopped,
        Cpu.getReg, Cpu.setReg, Cpu.setRip, Cpu.setFlags, Cpu.readOperand, Regs.get, Value.trunc,
        Size.mask, full, Flags.logic, Flags.fromResult, Value.isZero, Bool.beq_eq_decide_eq, bl, bm, bg, bf, zero, pcAt, offsets,
        BitVec.add_assoc]
    obtain ⟨dp, dl, dm, dg, df, dz⟩ := elapsed
    have runD : Replay s.rip (continuation s) s.regs.rsp (pollReadyTarget s u)
        [.user (observe (pollReadyTarget s u) testPollElapsed)] [] (pollElapsedTested s u) :=
      ordinary_step e ⟨38, by decide⟩ _ rfl (by simpa [pollReadyTarget]) (by simpa [Frame, pollReadyTarget, bm] using stable)
        (by simp [pollReadyTarget, zero]) rfl
    have rawE := conditional_step e (u := pollElapsedTested s u) ⟨39, by decide⟩ ⟨77, by decide⟩
      ⟨40, by decide⟩ .e 155 6 rfl (by simp [pcAt, offsets, BitVec.add_assoc])
      (by simp [pcAt, offsets, BitVec.add_assoc]) dp dl (by simpa [Frame, dm] using stable)
    have sel : Cc.e.eval (pollElapsedTested s u).flags = decide (u.regs.r14 = 0) := dz
    rw [sel] at rawE
    have runE : Replay s.rip (continuation s) s.regs.rsp (pollElapsedTested s u)
        [.user (observe (pollElapsedTested s u) branchPollElapsed)] [] (pollElapsedTarget s u) := by
      simpa [pollElapsedTarget, branchPollElapsed] using rawE
    refine ⟨by simpa [dispatchPollSuccess, pollSuccessTrace, zero] using ready.append (runD.append runE), ?_⟩
    have tail : TraceWithin s [.user (observe (pollReadyTarget s u) testPollElapsed),
        .user (observe (pollElapsedTested s u) branchPollElapsed)] := by
      intro obs listed
      simp only [List.mem_cons, List.not_mem_nil, or_false] at listed
      rcases listed with rfl | rfl
      · have atTest : (pollReadyTarget s u).rip = pcAt s.rip ⟨38, by decide⟩ := by simp [pollReadyTarget, zero]
        exact ⟨parent_fetch_within (length := 3) e atTest (by decide), AccessWithin.noData rfl rfl⟩
      · exact ⟨parent_fetch_within (length := 6) e dp (by decide), AccessWithin.noData rfl rfl⟩
    have inside : TraceWithin s (pollSuccessTrace s u) := by simpa [pollSuccessTrace, zero] using head.append tail
    simp [dispatchPollSuccess, pollElapsedTarget, zero, dm, dg, dl, df, inside]
  · refine ⟨by simpa [dispatchPollSuccess, pollSuccessTrace, zero] using ready, ?_⟩
    have inside : TraceWithin s (pollSuccessTrace s u) := by simpa [pollSuccessTrace, zero] using head
    simp [dispatchPollSuccess, pollReadyTarget, zero, bm, bg, bl, bf, inside]

end Discv5.ShellReceive.X86_64.Linux
