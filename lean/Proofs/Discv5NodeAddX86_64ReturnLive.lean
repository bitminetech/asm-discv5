import Proofs.Discv5NodeAddX86_64ContractProgress

namespace Discv5.NodeAdd.X86_64
open X86 Discv5.Baseline
set_option maxRecDepth 8192
set_option maxHeartbeats 2500000
set_option linter.unusedSimpArgs false

private theorem ordinary_live_of_rip_changed (s : Cpu) (i : Instr)
    (allowed : platformOrdinary i.op = true) (access : accessSupported i.op = true) (live : s.ms = none)
    (changed : (step i s).rip ≠ s.rip) : (step i s).ms = none := by
  cases i with
  | mk op len =>
    cases op <;> simp only [platformOrdinary, Bool.false_eq_true] at allowed
    all_goals repeat first | cases ‹Operand›
    all_goals simp only [accessSupported, moveAccess, binaryAccess, lowRegister, registerOrImmediate,
      Operand.isMem, Bool.false_eq_true, Bool.true_and, Bool.false_and, Bool.true_or, Bool.false_or,
      Bool.and_eq_true, if_false, if_true] at access
    all_goals simp [step, Cpu.stopped, Cpu.halt, Cpu.setRip, Cpu.setReg, Cpu.writeMem,
      Cpu.writeMem128, Cpu.writeOperand, Cpu.readOperand, Cpu.push, Cpu.popValue, live,
      Cpu.setRipChecked, Cpu.undefBits, Cpu.undefBit, Cpu.setFlags, stringIter, stepVex] at changed ⊢
    all_goals try cases ‹Operand›
    all_goals try cases ‹Operand›
    all_goals try cases ‹BinKind›
    all_goals try cases ‹UnKind›
    all_goals try cases ‹JmpTarget›
    all_goals try cases ‹Size›
    all_goals simp_all [Cpu.setReg, Cpu.writeMem, Cpu.writeOperand, Cpu.halt, Cpu.setRip,
      Cpu.undefBit, Cpu.setFlags, Cpu.setRipChecked]
    all_goals repeat' first | rfl | contradiction | (split <;> simp_all [Cpu.halt, Cpu.setRip, wellFormed2, Operand.isMem, Operand.locked])

private theorem supported_live_of_rip_changed (s : Cpu) (i : Instr)
    (supported : platformSupported i = true) (live : s.ms = none) (clear : s.flags.df = false)
    (changed : (step i s).rip ≠ s.rip) : (step i s).ms = none := by
  simp only [platformSupported, Bool.or_eq_true, decide_eq_true_eq] at supported
  rcases supported with (((ordinary | copy) | zero) | scan)
  · simp only [Bool.and_eq_true] at ordinary
    exact ordinary_live_of_rip_changed s i ordinary.1 ordinary.2 live changed
  · subst i
    by_cases empty : s.regs.rcx = 0#64
    · rw [Discv5.Copy.X86_64.iterationExit _ live empty]; exact live
    · rw [Discv5.Copy.X86_64.iteration _ live clear empty]; exact live
  · subst i
    by_cases empty : s.regs.rcx = 0#64
    · rw [Discv5.Zero.X86_64.iterationExit _ live empty]; exact live
    · have appliesStore : repApplies .rep .stos = true := by decide
      simp [Discv5.Zero.X86_64.zeroBytes, step, Cpu.stopped, live, Op.lockIllegal,
        appliesStore, RepPrefix.terminates, Regs.get, Regs.set, Cpu.getReg, Cpu.setReg, Cpu.setRip,
        Cpu.writeMem, stringIter, Value.writeView, Value.trunc, Size.mask, Size.bytes,
        Mem.writeSize, Mem.writeN, clear, empty]
  · subst i
    simp only [step, Op.lockIllegal, Op.anyLocked, Op.lockable, Cpu.setReg, Cpu.setRipChecked, Cpu.setRip,
      Cpu.setFlags, Cpu.readOperand, Cpu.writeOperand, Cpu.undefBit, Cpu.readMem, Cpu.halt, wellFormed2,
      Cpu.stopped, live, Operand.isMem, Operand.locked, Bool.false_and, Bool.not_false, Bool.false_or,
      Bool.false_eq_true, if_false, bitScanStep]
    repeat' first | exact live | contradiction | (split <;> simp_all [bitcntEncodable])

private theorem Replay.live_at_return {base stop : Val} {s t : Cpu} {events : List Access}
    (run : Replay base stop s events t) (clear : s.flags.df = false)
    (inside : s.rip ≠ stop) (returned : t.rip = stop) : t.ms = none := by
  induction run with
  | done => exact False.elim (inside returned)
  | @next s t i trace live away fetched rest ih =>
    have supported := linked_fetch_supported base s i fetched
    by_cases exited : (step i s).rip = stop
    · cases rest with
      | done =>
        exact supported_live_of_rip_changed s i supported live clear (fun eq => away (eq.symm.trans exited))
      | next _ running _ _ => exact False.elim (running exited)
    · have nextClear : (step i s).flags.df = false :=
        (congrArg (fun x => x.2.2.1) (supported_platform s i supported live clear)).trans clear
      exact ih nextClear exited returned

theorem native_abi_equal : requirements.abi := by
  intro g s t enr trace entry done
  have result := completed_reference_pointer entry done.1 done.2
  have outside : s.rip ≠ continuation s := by
    intro eq
    have member : callerCode s ∈ codeRegions s := by simp [codeRegions]
    have atEntry : (callerCode s).Contains s.rip := by
      have within := Discv5.Bucket.X86_64.offset_in (entry.codeValid _ member) (show 0 < Image.x86_64.length by decide)
      simpa [callerCode] using within
    exact entry.returnOutside _ member (eq ▸ atEntry)
  exact ⟨done.2, result.2.1, result.2.2.1, done.1.platform entry.directionClear,
    done.1.live_at_return entry.directionClear outside done.2⟩

end Discv5.NodeAdd.X86_64
