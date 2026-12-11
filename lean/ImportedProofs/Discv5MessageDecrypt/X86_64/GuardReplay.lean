import ImportedProofs.Discv5MessageDecrypt.X86_64.PrologueReplay

namespace Discv5.MessageDecrypt.X86_64

open X86 Crypto.Baseline Crypto.X86_64
open Crypto.X86_64.Linked (CodeAuthority)

def guardSites : List (Nat × Instr) :=
  [(41, subtractCounts), (44, borrowBranch), (46, compareMinimum),
   (50, shortBranch), (52, compareMaximum), (59, longBranch)]

set_option maxRecDepth 12000 in
set_option cbv.warning false in
theorem guard_sites : ((staticSites beforeCopy 0 102).drop 13).take 6 = guardSites := by cbv

private theorem guard_member {wc wg : UInt32} {off : Nat} {i : Instr}
    (atGuard : (off, i) ∈ guardSites) : (off, i) ∈ linkedSites wc wg := by
  rw [← guard_sites] at atGuard
  have inside := List.mem_of_mem_drop (List.mem_of_mem_take atGuard)
  unfold linkedSites
  repeat apply List.mem_append_left
  exact inside

theorem subtract_state (s : Cpu) (live : s.ms = none) :
    step subtractCounts s =
      {s with
        regs := s.regs.set .r15 (s.regs.get .r15 - s.regs.get .r14)
        flags := Flags.sub .q (s.regs.get .r15) (s.regs.get .r14) s.flags
        rip := s.rip + 3#64} := by
  rw [subtractCounts, step_sub_reg_reg _ _ _ live]
  simp [Cpu.getReg, Flags.subResult, Value.trunc_q, Value.writeView]

theorem cmp_guard_state (s : Cpu) (live : s.ms = none) (v : Val) (width : Nat) :
    step ⟨.bin .cmp .q (.reg .r15) (.imm v), width⟩ s =
      {s with flags := Flags.sub .q (s.regs.get .r15) v s.flags
              rip := s.rip + BitVec.ofNat 64 width} := by
  rw [step_cmp_reg_imm .q .r15 _ live]
  simp [Cpu.getReg, Value.trunc_q]

theorem conditional_state (s : Cpu) (live : s.ms = none)
    (condition : Cc) (delta : Val)
    (target : canonical (s.rip + 2#64 + delta) = true) :
    step ⟨.jcc condition delta, 2⟩ s =
      {s with rip := if condition.eval s.flags then s.rip + 2#64 + delta else s.rip + 2#64} :=
  step_jcc (len := 2) condition delta live (fun _ => target)

def guardInstructions (s : Cpu) : List Instr :=
  let subtract := step subtractCounts s
  let fall := step borrowBranch subtract
  let cmp := step compareMinimum fall
  if Cc.b.eval subtract.flags then [subtractCounts, borrowBranch]
  else if Cc.b.eval cmp.flags then [subtractCounts, borrowBranch, compareMinimum, shortBranch]
  else [subtractCounts, borrowBranch, compareMinimum, shortBranch, compareMaximum, longBranch]

theorem guard_execute (s : Cpu) :
    executeLinear (guardInstructions s) s = executeGuard s := by
  dsimp only [guardInstructions, executeGuard]
  split
  · rfl
  · split <;> rfl

set_option maxRecDepth 12000 in
set_option maxHeartbeats 9000000 in
set_option linter.unusedSimpArgs false in
theorem guard_path {base : Val} {wc wg : UInt32} {a : Authority} {s : Cpu}
    (code : CodeAuthority (chunks wc wg) base a) (pc : s.rip = base + 41#64)
    (live : s.ms = none) :
    ∃ events, WrapperPath base wc wg a s (guardInstructions s) events (executeGuard s) := by
  have target : canonical (base + 138#64) = true :=
    (code.code 138 (by rw [chunks_length]; decide)).1
  have stage : ∃ out events, WrapperPath base wc wg a s (guardInstructions s) events out := by
    dsimp only [guardInstructions]
    rw [subtract_state _ live]
    let sub := {s with
      regs := s.regs.set .r15 (s.regs.get .r15 - s.regs.get .r14)
      flags := Flags.sub .q (s.regs.get .r15) (s.regs.get .r14) s.flags
      rip := s.rip + 3#64}
    have subStep : step subtractCounts s = sub := subtract_state _ live
    have slive : sub.ms = none := live
    have target1 : canonical (sub.rip + 2#64 + 92#64) = true := by
      simpa [sub, pc, BitVec.add_assoc] using target
    have jump1 := conditional_state sub slive .b 92 target1
    change ∃ out events, WrapperPath base wc wg a s
      (if Cc.b.eval sub.flags then _ else
        if Cc.b.eval (step compareMinimum (step borrowBranch sub)).flags then _ else _) events out
    have step1 : WrapperStep base wc wg a s 41 subtractCounts [] :=
      wrapper_step code (guard_member (by simp [guardSites])) pc live (by decide)
        (.scalar ⟨.bin .sub .q (.reg .r15) (.reg .r14), rfl⟩) rfl (empty_data a)
    have step2 : WrapperStep base wc wg a sub 44 borrowBranch [] :=
      wrapper_step code (guard_member (by simp [guardSites])) (by simp [sub, pc, BitVec.add_assoc]) slive (by decide)
        (.scalar ⟨.branch .b 92, rfl⟩) rfl (empty_data a)
    by_cases borrow : Cc.b.eval sub.flags = true
    · rw [if_pos borrow]
      exact ⟨_, _, .cons step1 (subStep.symm ▸ WrapperPath.cons step2 (.nil _))⟩
    · rw [if_neg borrow]
      have fallEq : step borrowBranch sub = {sub with rip := base + 46#64} := by
        simpa [borrowBranch, borrow, sub, pc, BitVec.add_assoc] using jump1
      let fall := {sub with rip := base + 46#64}
      have came : step borrowBranch sub = fall := fallEq
      rw [came]
      have step3 : WrapperStep base wc wg a fall 46 compareMinimum [] :=
        wrapper_step code (guard_member (by simp [guardSites])) rfl slive (by decide)
          (.scalar ⟨.bin .cmp .q (.reg .r15) (.imm 17), rfl⟩) rfl (empty_data a)
      let cmp := {fall with flags := Flags.sub .q (fall.regs.get .r15) 17 fall.flags, rip := base + 50#64}
      have cmpEq : step compareMinimum fall = cmp := by
        simpa [compareMinimum, fall, cmp, BitVec.add_assoc] using cmp_guard_state fall slive 17 4
      rw [cmpEq]
      have liveCmp : cmp.ms = none := live
      have step4 : WrapperStep base wc wg a cmp 50 shortBranch [] :=
        wrapper_step code (guard_member (by simp [guardSites])) rfl liveCmp (by decide)
          (.scalar ⟨.branch .b 86, rfl⟩) rfl (empty_data a)
      by_cases short : Cc.b.eval cmp.flags = true
      · rw [if_pos short]
        exact ⟨_, _, .cons step1 (subStep.symm ▸ WrapperPath.cons step2 (came.symm ▸ WrapperPath.cons step3 (cmpEq.symm ▸ WrapperPath.cons step4 (.nil _))))⟩
      · rw [if_neg short]
        have intoLong : step shortBranch cmp = {cmp with rip := base + 52#64} := by
          have target2 : canonical (cmp.rip + 2#64 + 86#64) = true := by
            simpa [cmp, BitVec.add_assoc] using target
          rw [shortBranch, conditional_state cmp liveCmp .b 86 target2, if_neg short]
          simp [cmp, BitVec.add_assoc]
        let next := {cmp with rip := base + 52#64}
        have reached : step shortBranch cmp = next := intoLong
        have step5 : WrapperStep base wc wg a next 52 compareMaximum [] :=
          wrapper_step code (guard_member (by simp [guardSites])) rfl liveCmp (by decide)
            (.scalar ⟨.bin .cmp .q (.reg .r15) (.imm 1304), rfl⟩) rfl (empty_data a)
        let maximum := {next with flags := Flags.sub .q (next.regs.get .r15) 1304 next.flags, rip := base + 59#64}
        have maxEq : step compareMaximum next = maximum := by
          simpa [compareMaximum, next, maximum, BitVec.add_assoc] using cmp_guard_state next liveCmp 1304 7
        have step6 : WrapperStep base wc wg a maximum 59 longBranch [] :=
          wrapper_step code (guard_member (by simp [guardSites])) rfl liveCmp (by decide)
            (.scalar ⟨.branch .a 77, rfl⟩) rfl (empty_data a)
        have suffix : WrapperPath base wc wg a next [compareMaximum, longBranch] _ (step longBranch (step compareMaximum next)) :=
          .cons step5 (maxEq.symm ▸ WrapperPath.cons step6 (.nil _))
        exact ⟨_, _, .cons step1 (subStep.symm ▸ WrapperPath.cons step2 (came.symm ▸ WrapperPath.cons step3
          (cmpEq.symm ▸ WrapperPath.cons step4 (reached.symm ▸ suffix))))⟩
  obtain ⟨out, events, path⟩ := stage
  have endEq := path.executes
  rw [guard_execute] at endEq
  exact ⟨events, endEq.symm ▸ path⟩

end Discv5.MessageDecrypt.X86_64
