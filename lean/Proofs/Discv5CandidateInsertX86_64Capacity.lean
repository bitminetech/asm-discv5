import Proofs.Discv5CandidateInsertX86_64Scan

namespace Discv5.CandidateInsert.X86_64
open X86 Discv5.Baseline
set_option maxRecDepth 4096
set_option linter.unusedSimpArgs false

theorem capacityCompare (s : Cpu) (live : s.ms = none) :
    Effect s (retire 35 s) s.regs (s.rip + 4#64) ∧
      (retire 35 s).flags.cf = s.regs.r12.ult 16#64 := by
  change Effect s (step ⟨.bin .cmp .q (.reg .r12) (.imm 16), 4⟩ s) _ _ ∧
    (step ⟨.bin .cmp .q (.reg .r12) (.imm 16), 4⟩ s).flags.cf = _
  rw [step_cmp_reg_imm .q .r12 16 live]
  constructor
  · constructor <;> simp [Cpu.setFlags, Cpu.setRip, Cpu.getReg, Value.trunc_q, ambient, Discv5.CandidateFind.X86_64.ambient] <;> rfl
  · simp [Cpu.setFlags, Cpu.setRip, Cpu.getReg, Value.trunc_q, Flags.sub, Flags.subCF, Regs.get, Value.uval, BitVec.ult]

def capacityTrace (s : Cpu) : List Access := [event s.rip 35, event s.rip 36]

theorem capacityGuard {a : Authority} {initial s : Cpu} {index : Nat} (entry : Entry a initial)
    (start : ScanState initial s 35 index) (bound : index ≤ capacity) :
    ∃ t, Replay initial.rip (continuation initial) s (capacityTrace initial) t ∧
      ScanState initial t (if index < capacity then 37 else 64) index := by
  let u := retire 35 s
  have effect := capacityCompare s start.cursor.live
  have dst : s.rip + 4#64 = sitePC initial.rip 36 := start.cursor.pc ▸ site_add _ 35 36 4 (by decide)
  have obs : observe s (instructionAt 35) = event initial.rip 35 := by
    change (⟨s.rip, 4, none, none⟩ : Access) = _
    exact congrArg (fun p => (⟨p, 4, none, none⟩ : Access)) start.cursor.pc
  have p35 := effect.1.atSite entry start.cursor rfl dst obs
  have cmp : u.flags.cf = decide (index < capacity) := by
    rw [effect.2, start.indexReg]
    simp [BitVec.ult, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (show index < 2^64 by unfold capacity Discv5.Reference.CandidateFind.capacity at bound; omega), capacity, Discv5.Reference.CandidateFind.capacity]
  by_cases less : index < capacity
  · have p36 := p35.2.branchAt (j := 37) entry .ae 108 false rfl (by change (!u.flags.cf) = _; simp [cmp, less]) (by decide)
    refine ⟨_, p35.1.append p36.1, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · simpa [less] using p36.2
    · exact effect.1.regs.symm ▸ start.stackPtr
    · exact effect.1.regs.symm ▸ start.scratchReg
    · exact effect.1.regs.symm ▸ start.lookupReg
    · exact effect.1.regs.symm ▸ start.nodeReg
    · exact effect.1.regs.symm ▸ start.countReg
    · exact effect.1.regs.symm ▸ start.indexReg
  · have p36 := p35.2.branchAt (j := 64) entry .ae 108 true rfl (by change (!u.flags.cf) = _; simp [cmp, less]) (by decide)
    refine ⟨_, p35.1.append p36.1, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · simpa [less] using p36.2
    · exact effect.1.regs.symm ▸ start.stackPtr
    · exact effect.1.regs.symm ▸ start.scratchReg
    · exact effect.1.regs.symm ▸ start.lookupReg
    · exact effect.1.regs.symm ▸ start.nodeReg
    · exact effect.1.regs.symm ▸ start.countReg
    · exact effect.1.regs.symm ▸ start.indexReg

theorem scanFromEntry {a : Authority} {initial : Cpu} (entry : Entry a initial)
    (different : identifier initial.mem (localId initial) ≠ identifier initial.mem (node initial))
    (absent : candidateResult initial = 0#64) :
    ∃ t trace, NativeTrace initial.rip (continuation initial) initial trace t ∧
      ScanState initial t 35 (position (identifier initial.mem (lookup initial))
        (readNode initial.mem (node initial)) (active initial initial)) := by
  obtain ⟨p, prep, args⟩ := prepare entry
  obtain ⟨c, setup, ready⟩ := equalSetup entry args
  obtain ⟨call, _, _, _⟩ := enter_equal entry ready
  obtain ⟨e, _, callee, post, _, _⟩ := equalPost entry ready
  obtain ⟨b, branch, split⟩ := equalBranch entry post
  have unmatched : EqualBranched initial b false := by simpa [different] using split
  obtain ⟨f, setupFind, findReady⟩ := findSetup entry unmatched
  obtain ⟨findCall, _, _, _⟩ := enter_find entry findReady
  obtain ⟨q, _, findNative, findPostState, _, _⟩ := findPost entry findReady
  have zero : q.regs.rax = 0#64 := by
    rw [findPostState.value, findReference entry findReady, absent]
  obtain ⟨v, findBranchRun, found⟩ := findBranch entry findPostState
  have noMatch : FindBranched initial v false := by simpa [zero] using found
  obtain ⟨w, startRun, scan⟩ := scanStart entry noMatch
  obtain ⟨t, _, order, result, _⟩ := scanOrder entry scan (i := 0) (fuel := count initial) (by omega)
  rw [position_model] at result
  exact ⟨t, _, (((NativeTrace.ofReplay (prep.append setup)).append
    (NativeTrace.ofReplay call)).append callee).append
      ((NativeTrace.ofReplay (branch.append setupFind)).append ((NativeTrace.ofReplay findCall).append
        (findNative.append ((NativeTrace.ofReplay (findBranchRun.append startRun)).append order)))), result⟩

theorem position_limit {a : Authority} {initial : Cpu} (entry : Entry a initial) :
    position (identifier initial.mem (lookup initial)) (readNode initial.mem (node initial))
      (active initial initial) ≤ capacity := by
  have bound := position_bound (identifier initial.mem (lookup initial))
    (readNode initial.mem (node initial)) (active initial initial)
  have length : (active initial initial).length = count initial := by simp [active, count]
  rw [length] at bound
  exact Nat.le_trans bound entry.countLimit

theorem fullRejected {a : Authority} {initial : Cpu} (entry : Entry a initial)
    (different : identifier initial.mem (localId initial) ≠ identifier initial.mem (node initial))
    (absent : candidateResult initial = 0#64)
    (full : capacity ≤ position (identifier initial.mem (lookup initial))
      (readNode initial.mem (node initial)) (active initial initial)) :
    ∃ t trace, NativeTrace initial.rip (continuation initial) initial trace t ∧
      ABIFrame initial t ∧ Frame initial t.mem ∧ ambient t = ambient initial ∧ t.regs.rax = 0 := by
  obtain ⟨u, first, native, scan⟩ := scanFromEntry entry different absent
  obtain ⟨v, guard, edge⟩ := capacityGuard entry scan (position_limit entry)
  have noRoom : ¬position (identifier initial.mem (lookup initial))
      (readNode initial.mem (node initial)) (active initial initial) < capacity := by omega
  rw [if_neg noRoom] at edge
  obtain ⟨t, tail, abi, memory, stable, result⟩ := reject entry
    ⟨edge.cursor, edge.stackPtr, edge.scratchReg, edge.lookupReg, edge.nodeReg⟩
  exact ⟨t, _, native.append ((NativeTrace.ofReplay guard).append tail), abi, memory, stable, result⟩

end Discv5.CandidateInsert.X86_64
