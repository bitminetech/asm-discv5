import Proofs.Discv5ShellReceiveX86_64WindowsFetch
import Proofs.Discv5ShellReceiveWindowsWords

namespace Discv5.ShellReceive.X86_64.Windows

open X86 Discv5.Baseline
open Discv5.ShellReceive.WindowsWait (nonnegativeDelta pollIntervalWord)

set_option maxRecDepth 4096
set_option maxHeartbeats 1000000
set_option linter.unusedSimpArgs false

private def subtract : Instr := ⟨.bin .sub .q (.reg .r8) (.reg .rcx), 3⟩
private def skipClear : Instr := ⟨.jcc .ae 3, 2⟩
private def clear : Instr := ⟨.bin .xor .d (.reg .r8) (.reg .r8), 3⟩
private def loadCap : Instr := ⟨.mov .d (.reg .rax) (.imm 0x7fffffff), 5⟩
private def compareCap : Instr := ⟨.bin .cmp .q (.reg .r8) (.reg .rax), 3⟩
private def selectCap : Instr := ⟨.cmov .a .q .r8 (.reg .rax), 4⟩
private def saveCap : Instr := ⟨.mov .d (.reg .r14) (.reg .r8), 3⟩

theorem intervalDecode :
    ((chunks.drop 13).take 7).map decode =
      [subtract, skipClear, clear, loadCap, compareCap, selectCap, saveCap].map some := by
  decide +kernel

private theorem full_mask (x : Val) : x &&& 0xffffffffffffffff#64 = x :=
  BitVec.and_allOnes

theorem interval_subtract (s : Cpu) (live : s.ms = none) :
    let u := step subtract s
    u.regs.r8 = s.regs.r8 - s.regs.rcx ∧
    u.flags.cf = decide (s.regs.r8.toNat < s.regs.rcx.toNat) ∧
    u.rip = s.rip + 3 ∧ u.ms = none := by
  simp [subtract, step, wellFormed2, Operand.isMem, Cpu.stopped, live,
    Cpu.getReg, Cpu.setReg, Cpu.setFlags, Cpu.setRip, Cpu.readOperand, Cpu.writeOperand,
    Regs.get, Regs.set, Value.writeView, Flags.subResult, Flags.sub, Flags.subCF,
    Value.trunc, Value.uval, Size.mask, full_mask]

theorem interval_branch (s : Cpu) (live : s.ms = none)
    (target : canonical (s.rip + 2 + 3) = true) :
    step skipClear s =
      { s with rip := if s.flags.cf then s.rip + 2 else s.rip + 2 + 3 } := by
  rw [skipClear, step_jcc .ae 3 live (fun _ => target)]
  cases h : s.flags.cf <;> simp [Cc.eval, h]

theorem interval_clear (s : Cpu) (live : s.ms = none) :
    (step clear s).regs.r8 = 0 ∧ (step clear s).ms = none := by
  simp [clear, step, wellFormed2, Operand.isMem, Cpu.stopped, live,
    Cpu.getReg, Cpu.setReg, Cpu.setFlags, Cpu.setRip, Cpu.readOperand, Cpu.writeOperand,
    Regs.get, Regs.set, Value.writeView, Value.trunc, Size.mask]

private theorem cap_condition (x : Val) :
    Cc.a.eval (Flags.sub .q x 2147483647#64 f) = decide (2147483647 < x.toNat) := by
  have full : Size.q.mask = BitVec.allOnes 64 := rfl
  have zero : Value.isZero .q (x - 2147483647#64) = (x == 2147483647#64) := by
    have hm (a : Val) : a &&& Size.q.mask = a := by
      rw [full, BitVec.and_allOnes]
    apply Bool.eq_iff_iff.mpr
    simp only [Value.isZero, Value.trunc, hm, beq_iff_eq, BitVec.sub_eq_add_neg,
      BitVec.neg_eq_not_add]
    bv_decide
  simp only [Cc.eval, Flags.sub, Flags.subCF, Flags.subResult, Flags.fromResult,
    Value.uval, Value.trunc, full, BitVec.and_allOnes, zero]
  rcases Nat.lt_trichotomy x.toNat 2147483647 with h | h | h
  · simp [h, Nat.not_lt.mpr (Nat.le_of_lt h)]
  · have same : x = 2147483647#64 := BitVec.eq_of_toNat_eq h
    subst x
    decide
  · have diff : x ≠ 2147483647#64 := by
      intro same
      subst x
      exact (by decide : ¬ 2147483647 < (2147483647#64).toNat) h
    simp [h, Nat.not_lt.mpr (Nat.le_of_lt h), diff]

theorem lowWord_mask (x : Val) :
    x &&& 4294967295#64 = (x.truncate 32).zeroExtend 64 := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_and, BitVec.toNat_setWidth_of_le (by decide : 32 ≤ 64)]
  exact Nat.and_two_pow_sub_one_eq_mod x.toNat 32

private theorem cap_mask (x : Val) :
    x &&& 4294967295#64 &&& 4294967295#64 =
      (x.truncate 32).zeroExtend 64 := by
  rw [BitVec.and_assoc, BitVec.and_self, lowWord_mask]

private theorem cap_load (s : Cpu) (live : s.ms = none) :
    step loadCap s = { s with regs := { s.regs with rax := 0x7fffffff }, rip := s.rip + 5 } := by
  rw [loadCap, step_mov_reg_imm .d .rax 0x7fffffff live]
  rfl

private theorem cap_compare (s : Cpu) (live : s.ms = none) :
    step compareCap s = { s with
      flags := Flags.sub .q s.regs.r8 s.regs.rax s.flags
      rip := s.rip + 3 } := by
  simp [compareCap, step, wellFormed2, Operand.isMem, Cpu.stopped, live, Cpu.getReg,
    Cpu.setFlags, Cpu.setRip, Cpu.readOperand, Regs.get]

private theorem cap_select (s : Cpu) (live : s.ms = none) :
    step selectCap s = { s with regs := { s.regs with
      r8 := if Cc.a.eval s.flags then s.regs.rax else s.regs.r8 }, rip := s.rip + 4 } := by
  simp [selectCap, step, Cpu.stopped, live, Cpu.getReg, Cpu.setReg, Cpu.setRip,
    Cpu.readOperand, Regs.get, Regs.set, Value.writeView, Value.trunc, Size.mask, full_mask]

private theorem cap_save (s : Cpu) (live : s.ms = none) :
    step saveCap s = { s with regs := { s.regs with
      r14 := (s.regs.r8.truncate 32).zeroExtend 64 }, rip := s.rip + 3 } := by
  simp [saveCap, step, wellFormed2, Operand.isMem, Cpu.stopped, live,
    Cpu.getReg, Cpu.setReg, Cpu.setRip, Cpu.readOperand, Cpu.writeOperand,
    Regs.get, Regs.set, Value.writeView, Value.trunc, Size.mask, cap_mask]

def calculateCap (s : Cpu) : Cpu :=
  step saveCap (step selectCap (step compareCap (step loadCap s)))

theorem interval_cap (s : Cpu) (live : s.ms = none) :
    let timeout := if maxPollInterval < s.regs.r8.toNat then 0x7fffffff else s.regs.r8
    (calculateCap s).regs.r8 = timeout ∧
      (calculateCap s).regs.r14 = (timeout.truncate 32).zeroExtend 64 := by
  simp [calculateCap, cap_load, cap_compare, cap_select, cap_save, live, cap_condition,
    maxPollInterval]

/-- The deadline and first clock sample are in R8 and RCX on entry to
this sequence. The only branch skips the clearing instruction when the
unsigned subtract does not borrow. -/
def calculateInterval (s : Cpu) : Cpu :=
  let subtracted := step subtract s
  let branched := step skipClear subtracted
  calculateCap (if subtracted.flags.cf then step clear branched else branched)

theorem interval_registers (s : Cpu) (live : s.ms = none)
    (target : canonical (s.rip + 3 + 2 + 3) = true) :
    let timeout := pollIntervalWord s.regs.r8 s.regs.rcx
    (calculateInterval s).regs.r8 = timeout ∧
      (calculateInterval s).regs.r14 = (timeout.truncate 32).zeroExtend 64 := by
  let u := step subtract s
  have h := interval_subtract s live
  change u.regs.r8 = _ ∧ u.flags.cf = _ ∧ u.rip = _ ∧ u.ms = none at h
  obtain ⟨difference, borrow, pc, liveU⟩ := h
  let v := step skipClear u
  have branch : v = { u with rip := if u.flags.cf then u.rip + 2 else u.rip + 2 + 3 } :=
    interval_branch u liveU (by rw [pc]; exact target)
  have ready : v.ms = none := by rw [branch]; exact liveU
  let delta := if u.flags.cf then step clear v else v
  change (calculateCap delta).regs.r8 = _ ∧ (calculateCap delta).regs.r14 = _
  have deltaLive : delta.ms = none := by
    unfold delta
    split
    · exact (interval_clear v ready).2
    · exact ready
  have deltaWord : delta.regs.r8 = nonnegativeDelta s.regs.r8 s.regs.rcx := by
    unfold delta nonnegativeDelta
    by_cases underflow : s.regs.r8.toNat < s.regs.rcx.toNat
    · simpa [borrow, underflow] using (interval_clear v ready).1
    · simpa [borrow, underflow, branch] using difference
  simpa [pollIntervalWord, maxPollInterval, deltaWord] using interval_cap delta deltaLive

private theorem arithmetic_replay {g api table socket deadline owner s}
    (entry : Entry g api table socket deadline owner) (stable : Frame owner s)
    (slot : Fin chunks.length) (live : s.ms = none) (pc : s.rip = (Site.wrapper slot).pc owner.rip)
    (instr : Instr) (decoded : decode (Site.wrapper slot).encoding = some instr)
    (read : (observe s instr).read = none) (write : (observe s instr).write = none) :
    Replay g api owner socket s none [.nativeInstruction (observe s instr)] [] (step instr s) none := by
  have region : (⟨owner.rip, body.length⟩ : Region) ∈ linkedCode owner := by simp [linkedCode, codeRegions]
  have loaded := stable_loaded entry stable region entry.wrapper
  exact retire_wrapper entry loaded slot live pc decoded (by
    constructor
    · intro a n seen
      rw [read] at seen
      contradiction
    · intro a n seen
      rw [write] at seen
      contradiction)

private theorem subtract_state (s : Cpu) (live : s.ms = none) :
    step subtract s = {s with
      regs := {s.regs with r8 := s.regs.r8 - s.regs.rcx}
      flags := Flags.sub .q s.regs.r8 s.regs.rcx s.flags
      rip := s.rip + 3} := by
  simp [subtract, step, wellFormed2, Operand.isMem, Cpu.stopped, live,
    Cpu.getReg, Cpu.setReg, Cpu.setFlags, Cpu.setRip, Cpu.readOperand, Cpu.writeOperand,
    Regs.get, Regs.set, Value.writeView, Flags.subResult, Value.trunc, Size.mask, full_mask]

private theorem clear_state (s : Cpu) (live : s.ms = none) :
    (step clear s).ms = none ∧ (step clear s).mem = s.mem ∧ (step clear s).rip = s.rip + 3#64 := by
  simp [clear, step, wellFormed2, Operand.isMem, Cpu.stopped, live,
    Cpu.getReg, Cpu.setReg, Cpu.setFlags, Cpu.setRip, Cpu.readOperand, Cpu.writeOperand,
    Regs.get, Regs.set, Value.writeView, Value.trunc, Size.mask, Flags.logic, Flags.fromResult,
    Cpu.undefBit]

def intervalProtected (s : Cpu) : Val × Val × Val × Val :=
  (s.regs.rsp, s.regs.rbx, s.regs.rbp, s.regs.r12)

theorem calculate_interval_replay {g api table socket deadline owner s}
    (entry : Entry g api table socket deadline owner) (stable : Frame owner s)
    (live : s.ms = none) (pc : s.rip = (Site.wrapper ⟨13, by decide⟩).pc owner.rip) :
    ∃ trace, Replay g api owner socket s none trace [] (calculateInterval s) none ∧
      trace.length ≤ 7 ∧ (calculateInterval s).ms = none ∧
      (calculateInterval s).rip = (Site.wrapper ⟨20, by decide⟩).pc owner.rip ∧
      (calculateInterval s).mem = s.mem ∧
      (calculateInterval s).regs.r8 = pollIntervalWord s.regs.r8 s.regs.rcx ∧
      (calculateInterval s).regs.r14 = ((pollIntervalWord s.regs.r8 s.regs.rcx).truncate 32).zeroExtend 64 ∧
      intervalProtected (calculateInterval s) = intervalProtected s ∧
      (calculateInterval s).flags.df = s.flags.df := by
  let a := step subtract s
  let b := step skipClear a
  let c := if a.flags.cf then step clear b else b
  have code : (⟨owner.rip, body.length⟩ : Region) ∈ linkedCode owner := by simp [linkedCode, codeRegions]
  have valid := entry.regionsValid (⟨owner.rip, body.length⟩ : Region) (by simp [code])
  have canon : canonical (s.rip + 3 + 2 + 3) = true := by
    have start : (⟨owner.rip, body.length⟩ : Region).Contains
        ((Site.wrapper ⟨16, by decide⟩).pc owner.rip) :=
      Discv5.Bucket.X86_64.offset_in valid (by change 46 < body.length; decide)
    rw [pc]
    change canonical (owner.rip + 38#64 + 3#64 + 2#64 + 3#64) = true
    rw [BitVec.add_assoc, BitVec.add_assoc, BitVec.add_assoc]
    exact (entry.execute _ code _ start).2
  have aState := subtract_state s live
  have aLive : a.ms = none := by dsimp only [a]; rw [aState]; exact live
  have aMem : a.mem = s.mem := by dsimp only [a]; rw [aState]
  have aPC : a.rip = (Site.wrapper ⟨14, by decide⟩).pc owner.rip := by
    dsimp only [a]
    rw [aState]
    change s.rip + 3#64 = owner.rip + 41#64
    rw [pc]
    change owner.rip + 38#64 + 3#64 = _
    rw [BitVec.add_assoc]
    rfl
  have bState : b = {a with rip := if a.flags.cf then a.rip + 2 else a.rip + 2 + 3} := by
    apply interval_branch a aLive
    have apc : a.rip = s.rip + 3 := (interval_subtract s live).2.2.1
    rw [apc]
    exact canon
  have bLive : b.ms = none := by rw [bState]; exact aLive
  have bMem : b.mem = s.mem := by rw [bState]; exact aMem
  have stableOf (t : Cpu) (memory : t.mem = s.mem) : Frame owner t := by
    intro z outside
    rw [memory]
    exact stable z outside
  have asStep := arithmetic_replay entry stable ⟨13, by decide⟩ live pc subtract (by decide +kernel) rfl rfl
  have bsStep := arithmetic_replay entry (stableOf a aMem) ⟨14, by decide⟩ aLive aPC
    skipClear (by decide +kernel) rfl rfl
  have base := asStep.append bsStep
  have cReady : ∃ trace, Replay g api owner socket s none trace [] c none ∧
      trace.length ≤ 3 ∧ c.ms = none ∧ c.mem = s.mem ∧
      c.rip = (Site.wrapper ⟨16, by decide⟩).pc owner.rip := by
    cases cf : a.flags.cf
    · have same : c = b := by simp only [c, cf, Bool.false_eq_true, if_false]
      rw [same]
      refine ⟨_, base, by change 2 ≤ 3; decide, bLive, bMem, ?_⟩
      rw [bState, cf, aPC]
      change owner.rip + 41#64 + 2#64 + 3#64 = owner.rip + 46#64
      simp only [BitVec.add_assoc]
      rfl
    · have same : c = step clear b := by simp only [c, cf, if_true]
      have pcB : b.rip = (Site.wrapper ⟨15, by decide⟩).pc owner.rip := by
        rw [bState, cf, aPC]
        change owner.rip + 41#64 + 2#64 = owner.rip + 43#64
        rw [BitVec.add_assoc]
        rfl
      have cStep := arithmetic_replay entry (stableOf b bMem) ⟨15, by decide⟩ bLive pcB
        clear (by decide +kernel) rfl rfl
      rw [same]
      refine ⟨_, base.append cStep, by change 3 ≤ 3; decide, ?_, ?_, ?_⟩
      · exact (clear_state b bLive).1
      · exact (clear_state b bLive).2.1.trans bMem
      · rw [(clear_state b bLive).2.2]
        rw [pcB]
        change owner.rip + 43#64 + 3#64 = owner.rip + 46#64
        rw [BitVec.add_assoc]
        rfl
  obtain ⟨trace, cStep, cSize, cLive, cMem, cPC⟩ := cReady
  let d := step loadCap c
  let e := step compareCap d
  let f := step selectCap e
  let result := step saveCap f
  have dState := cap_load c cLive
  have dLive : d.ms = none := by dsimp only [d]; rw [dState]; exact cLive
  have dMem : d.mem = s.mem := by dsimp only [d]; rw [dState]; exact cMem
  have dPC : d.rip = (Site.wrapper ⟨17, by decide⟩).pc owner.rip := by
    dsimp only [d]; rw [dState]
    change c.rip + 5#64 = _
    rw [cPC]
    change owner.rip + 46#64 + 5#64 = owner.rip + 51#64
    rw [BitVec.add_assoc]
    rfl
  have eState := cap_compare d dLive
  have eLive : e.ms = none := by dsimp only [e]; rw [eState]; exact dLive
  have eMem : e.mem = s.mem := by dsimp only [e]; rw [eState]; exact dMem
  have ePC : e.rip = (Site.wrapper ⟨18, by decide⟩).pc owner.rip := by
    dsimp only [e]; rw [eState]
    change d.rip + 3#64 = _
    rw [dPC]
    change owner.rip + 51#64 + 3#64 = owner.rip + 54#64
    rw [BitVec.add_assoc]
    rfl
  have fState := cap_select e eLive
  have fLive : f.ms = none := by dsimp only [f]; rw [fState]; exact eLive
  have fMem : f.mem = s.mem := by dsimp only [f]; rw [fState]; exact eMem
  have fPC : f.rip = (Site.wrapper ⟨19, by decide⟩).pc owner.rip := by
    dsimp only [f]; rw [fState]
    change e.rip + 4#64 = _
    rw [ePC]
    change owner.rip + 54#64 + 4#64 = owner.rip + 58#64
    rw [BitVec.add_assoc]
    rfl
  have dStep := arithmetic_replay entry (stableOf c cMem) ⟨16, by decide⟩ cLive cPC
    loadCap (by decide +kernel) rfl rfl
  have eStep := arithmetic_replay entry (stableOf d dMem) ⟨17, by decide⟩ dLive dPC
    compareCap (by decide +kernel) rfl rfl
  have fStep := arithmetic_replay entry (stableOf e eMem) ⟨18, by decide⟩ eLive ePC
    selectCap (by decide +kernel) rfl rfl
  have last := arithmetic_replay entry (stableOf f fMem) ⟨19, by decide⟩ fLive fPC
    saveCap (by decide +kernel) rfl rfl
  have state := cap_save f fLive
  refine ⟨_, (((cStep.append dStep).append eStep).append fStep).append last, ?_, ?_, ?_, ?_,
    (interval_registers s live canon).1, (interval_registers s live canon).2, ?_, ?_⟩
  · simp only [List.length_append, List.length_cons, List.length_nil]
    omega
  · change result.ms = none
    dsimp only [result]
    rw [state]
    exact fLive
  · change result.rip = _
    dsimp only [result]
    rw [state]
    change f.rip + 3#64 = _
    rw [fPC]
    change owner.rip + 58#64 + 3#64 = owner.rip + 61#64
    rw [BitVec.add_assoc]
    rfl
  · change result.mem = s.mem
    dsimp only [result]
    rw [state]
    exact fMem

  · have ac : intervalProtected a = intervalProtected s := by
      dsimp only [a]
      rw [aState]
      rfl
    have bc : intervalProtected b = intervalProtected s := by rw [bState]; exact ac
    have cc : intervalProtected c = intervalProtected s := by
      by_cases skip : a.flags.cf <;> simp only [c, skip, if_true, if_false]
      · have kept : intervalProtected (step clear b) = intervalProtected b := by
          simp [intervalProtected, clear, step, wellFormed2, Operand.isMem, Cpu.stopped, bLive,
            Cpu.getReg, Cpu.setReg, Cpu.setFlags, Cpu.setRip, Cpu.readOperand, Cpu.writeOperand,
            Regs.get, Regs.set, Value.writeView, Value.trunc, Size.mask, Cpu.undefBit, Oracle.draw]
        exact kept.trans bc
      · exact bc
    have dc : intervalProtected d = intervalProtected c := by dsimp only [d]; rw [dState]; rfl
    have ec : intervalProtected e = intervalProtected d := by dsimp only [e]; rw [eState]; rfl
    have fc : intervalProtected f = intervalProtected e := by dsimp only [f]; rw [fState]; rfl
    have lastKeeps : intervalProtected result = intervalProtected f := by dsimp only [result]; rw [state]; rfl
    exact lastKeeps.trans (fc.trans (ec.trans (dc.trans cc)))
  · have aDF : a.flags.df = s.flags.df := by
      dsimp only [a]
      rw [aState]
      rfl
    have bDF : b.flags.df = s.flags.df := by rw [bState]; exact aDF
    have clearDF : (step clear b).flags.df = b.flags.df := by
      simp [clear, step, wellFormed2, Operand.isMem, Cpu.stopped, bLive, Cpu.getReg, Cpu.setReg,
        Cpu.setFlags, Cpu.setRip, Cpu.readOperand, Cpu.writeOperand, Regs.get, Regs.set, Cpu.undefBit,
        Oracle.draw, Flags.logic, Flags.fromResult]
    have cDF : c.flags.df = s.flags.df := by
      by_cases borrow : a.flags.cf <;> simp only [c, borrow, if_true, if_false]
      · exact clearDF.trans bDF
      · exact bDF
    have dDF : d.flags.df = s.flags.df := by dsimp only [d]; rw [dState]; exact cDF
    have eDF : e.flags.df = s.flags.df := by dsimp only [e]; rw [eState]; exact dDF
    have fDF : f.flags.df = s.flags.df := by dsimp only [f]; rw [fState]; exact eDF
    change result.flags.df = _
    dsimp only [result]
    rw [state]
    exact fDF

private def compareSample : Instr :=
  ⟨.bin .cmp .q (.reg .rax) (.mem {base := some .rbp}), 4⟩
private def skipRetry : Instr := ⟨.jcc .ae 16, 2⟩
private def setRetry : Instr := ⟨.mov .d (.reg .r13) (.imm 1237), 6⟩
private def skipErrorCall : Instr := ⟨.jmp (.rel 8), 2⟩

private theorem compare_sample_state (s : Cpu) (live : s.ms = none) :
    step compareSample s = {s with
      flags := Flags.sub .q s.regs.rax (s.mem.readSize .q s.regs.rbp) s.flags
      rip := s.rip + 4} := by
  simp [compareSample, step, Cpu.stopped, live, wellFormed2, Operand.isMem,
    Cpu.getReg, Cpu.readOperand, Cpu.readMem, Cpu.setFlags, Cpu.setRip, Ea.addr, Ea.offset, Regs.get]

theorem confirmDecode :
    ((chunks.drop 64).take 4).map decode =
      [compareSample, skipRetry, setRetry, skipErrorCall].map some := by
  decide +kernel

def confirmDeadline (s : Cpu) : Cpu :=
  let compared := step compareSample s
  let branched := step skipRetry compared
  if compared.flags.cf then step skipErrorCall (step setRetry branched) else branched

/-- The confirmation reads the stable deadline through RBP and compares
it with the second precise clock sample in RAX. R13 begins with zero. -/
theorem confirm_deadline (s : Cpu) (live : s.ms = none) (initial : s.regs.r13 = 0)
    (target : canonical (s.rip + 22) = true) :
    let result := confirmDeadline s
    result.regs.r13 =
      (if (s.mem.readSize .q s.regs.rbp).toNat ≤ s.regs.rax.toNat then 0 else 1237) ∧
    result.rip = s.rip + 22 := by
  let compared := step compareSample s
  have cmp : compared = _ := compare_sample_state s live
  have carry : compared.flags.cf =
      decide (s.regs.rax.toNat < (s.mem.readSize .q s.regs.rbp).toNat) := by
    rw [cmp]
    simp [Flags.sub, Flags.subCF, Value.uval, Value.trunc, Size.mask, full_mask]
  have comparedLive : compared.ms = none := by rw [cmp]; exact live
  have branchTarget : canonical (compared.rip + 2 + 16) = true := by
    rw [cmp]
    simpa [BitVec.add_assoc] using target
  unfold confirmDeadline
  change (if compared.flags.cf then step skipErrorCall (step setRetry (step skipRetry compared))
          else step skipRetry compared).regs.r13 = _ ∧
    (if compared.flags.cf then step skipErrorCall (step setRetry (step skipRetry compared))
          else step skipRetry compared).rip = _
  rw [skipRetry, step_jcc .ae 16 comparedLive (fun _ => branchTarget)]
  by_cases due : (s.mem.readSize .q s.regs.rbp).toNat ≤ s.regs.rax.toNat
  · have noCarry : compared.flags.cf = false := by simp [carry, Nat.not_lt.mpr due]
    simp only [Cc.eval, noCarry, Bool.not_false, Bool.false_eq_true, if_false, if_true]
    simp [cmp, due, initial, BitVec.add_assoc]
  · have early := Nat.lt_of_not_ge due
    have moved (t : Cpu) (liveT : t.ms = none) :
        step setRetry t = {t with regs := {t.regs with r13 := 1237}, rip := t.rip + 6} := by
      rw [setRetry, step_mov_reg_imm .d .r13 1237 liveT]
      rfl
    have earlyCarry : compared.flags.cf = true := by simp [carry, early]
    simp only [Cc.eval, earlyCarry, if_true, Bool.not_true, Bool.false_eq_true, if_false]
    rw [cmp]
    simp only [moved, live]
    have jump (t : Cpu) (liveT : t.ms = none)
        (canon : canonical (t.rip + 2 + 8) = true) :
        step skipErrorCall t = {t with rip := t.rip + 2 + 8} := by
      rw [skipErrorCall, step_jmp_rel 8 liveT canon]
      rfl
    rw [jump]
    · simp [due, BitVec.add_assoc]
    · rfl
    · simpa [BitVec.add_assoc] using target

theorem confirm_deadline_replay {g api table socket deadline owner s}
    (entry : Entry g api table socket deadline owner) (stable : Frame owner s)
    (live : s.ms = none) (initial : s.regs.r13 = 0)
    (pc : s.rip = (Site.wrapper ⟨64, by decide⟩).pc owner.rip)
    (deadlinePtr : s.regs.rbp = owner.regs.rsi) :
    ∃ trace, Replay g api owner socket s none trace [] (confirmDeadline s) none ∧ trace.length ≤ 4 ∧
      (confirmDeadline s).mem = s.mem ∧ (confirmDeadline s).ms = none ∧
      (confirmDeadline s).regs.rsp = s.regs.rsp ∧ (confirmDeadline s).regs.r12 = s.regs.r12 ∧
      (confirmDeadline s).regs.r13 =
        (if (s.mem.readSize .q s.regs.rbp).toNat ≤ s.regs.rax.toNat then 0 else 1237) ∧
      (confirmDeadline s).rip = owner.rip + 0x11f := by
  let a := step compareSample s
  let b := step skipRetry a
  let c := step setRetry b
  let w := step skipErrorCall c
  let region : Region := ⟨owner.rip, body.length⟩
  have code : region ∈ linkedCode owner := by simp [region, linkedCode, codeRegions]
  have valid := entry.regionsValid region (by simp [code])
  have targetIn : region.Contains (owner.rip + 0x11f#64) :=
    Discv5.Bucket.X86_64.offset_in valid (by change 0x11f < body.length; decide)
  have target : canonical (s.rip + 22) = true := by
    rw [pc]
    change canonical (owner.rip + 0x109#64 + 22#64) = true
    rw [BitVec.add_assoc]
    exact (entry.execute _ code _ targetIn).2
  have loaded := stable_loaded entry stable code entry.wrapper
  have deadlineRead : Reads g owner s.regs.rbp 8 := by
    have valid := entry.regionsValid (deadlineWord owner) (by simp [stableData])
    rw [deadlinePtr]
    exact ⟨fun j fit => ⟨deadlineWord owner, by simp [ownerReads],
      Discv5.Bucket.X86_64.offset_in valid fit⟩,
      fun j fit => entry.reads _ (by simp [stableData]) _ (Discv5.Bucket.X86_64.offset_in valid fit)⟩
  have loan : AccessLoan g owner s compareSample := by
    constructor
    · intro p n seen
      have addr : (observe s compareSample).read = some (s.regs.rbp, 8) := by
        simp [observe, Discv5.ShellReceive.X86_64.Linux.observe, compareSample, Ea.addr,
          Ea.offset, Regs.get, Size.bytes]
      rw [addr, Option.some.injEq, Prod.mk.injEq] at seen
      obtain ⟨rfl, rfl⟩ := seen
      exact deadlineRead
    · intro p n seen
      contradiction
  have aStep := retire_wrapper (error := none) entry loaded ⟨64, by decide⟩ live pc (by decide +kernel) loan
  have aState : a = _ := compare_sample_state s live
  have aLive : a.ms = none := by rw [aState]; exact live
  have aPC : a.rip = (Site.wrapper ⟨65, by decide⟩).pc owner.rip := by
    rw [aState]
    change s.rip + 4#64 = _
    rw [pc]
    change owner.rip + 0x109#64 + 4#64 = owner.rip + 0x10d#64
    rw [BitVec.add_assoc]
    rfl
  have frameOf (v : Cpu) (memory : v.mem = s.mem) : Frame owner v := by
    intro p outside
    rw [memory]
    exact stable p outside
  have aFrame : Frame owner a := frameOf _ (by rw [aState])
  have bStep := arithmetic_replay entry aFrame ⟨65, by decide⟩ aLive aPC
    skipRetry (by decide +kernel) rfl rfl
  have branchCanon : canonical (a.rip + 2 + 16) = true := by
    rw [aPC]
    change canonical (owner.rip + 0x10d#64 + 2#64 + 16#64) = true
    simp only [BitVec.add_assoc]
    exact (entry.execute _ code _ targetIn).2
  have bState : b = {a with rip := if a.flags.cf then a.rip + 2 else a.rip + 2 + 16} := by
    dsimp only [b]
    rw [skipRetry, step_jcc .ae 16 aLive (fun _ => branchCanon)]
    cases cf : a.flags.cf <;> simp [Cc.eval, cf]
  have bLive : b.ms = none := by rw [bState]; exact aLive
  have bMem : b.mem = s.mem := by rw [bState, aState]
  have semantic := confirm_deadline s live initial target
  have finishPC : (confirmDeadline s).rip = owner.rip + 0x11f := by
    rw [semantic.2, pc]
    change owner.rip + 0x109#64 + 22#64 = _
    rw [BitVec.add_assoc]
    rfl
  have path : ∃ trace, Replay g api owner socket s none trace [] (confirmDeadline s) none ∧
      trace.length ≤ 4 ∧ (confirmDeadline s).mem = s.mem ∧ (confirmDeadline s).ms = none ∧
      (confirmDeadline s).regs.rsp = s.regs.rsp ∧ (confirmDeadline s).regs.r12 = s.regs.r12 := by
    cases cf : a.flags.cf
    · have exit : confirmDeadline s = b := by
        change (if a.flags.cf then w else b) = b
        simp [cf]
      rw [exit]
      refine ⟨_, aStep.append bStep, by change 2 ≤ 4; decide, bMem, bLive, ?_, ?_⟩
      · rw [bState, aState]
      · rw [bState, aState]
    · have exit : confirmDeadline s = w := by
        change (if a.flags.cf then w else b) = w
        simp [cf]
      have bPC : b.rip = (Site.wrapper ⟨66, by decide⟩).pc owner.rip := by
        rw [bState, cf, aPC]
        change owner.rip + 0x10d#64 + 2#64 = owner.rip + 0x10f#64
        rw [BitVec.add_assoc]
        rfl
      have cState : c = {b with regs := {b.regs with r13 := 1237}, rip := b.rip + 6} := by
        dsimp only [c]
        rw [setRetry, step_mov_reg_imm .d .r13 1237 bLive]
        rfl
      have cLive : c.ms = none := by rw [cState]; exact bLive
      have cPC : c.rip = (Site.wrapper ⟨67, by decide⟩).pc owner.rip := by
        rw [cState]
        change b.rip + 6#64 = _
        rw [bPC]
        change owner.rip + 0x10f#64 + 6#64 = owner.rip + 0x115#64
        rw [BitVec.add_assoc]
        rfl
      have canon : canonical (c.rip + 2 + 8) = true := by
        rw [cPC]
        change canonical (owner.rip + 0x115#64 + 2#64 + 8#64) = true
        simp only [BitVec.add_assoc]
        exact (entry.execute _ code _ targetIn).2
      have wState : w = {c with rip := c.rip + 2 + 8} := by
        dsimp only [w]
        rw [skipErrorCall, step_jmp_rel 8 cLive canon]
        rfl
      have cStep := arithmetic_replay entry (frameOf b bMem) ⟨66, by decide⟩ bLive bPC
        setRetry (by decide +kernel) rfl rfl
      have wStep := arithmetic_replay entry (frameOf c (by rw [cState]; exact bMem)) ⟨67, by decide⟩
        cLive cPC skipErrorCall (by decide +kernel) rfl rfl
      rw [exit]
      refine ⟨_, ((aStep.append bStep).append cStep).append wStep, by change 4 ≤ 4; decide, ?_, ?_, ?_, ?_⟩
      · rw [wState, cState]; exact bMem
      · rw [wState]; exact cLive
      · rw [wState, cState, bState, aState]
      · rw [wState, cState, bState, aState]
  obtain ⟨trace, replay, count, mem, running, stack, out⟩ := path
  exact ⟨trace, replay, count, mem, running, stack, out, semantic.1, finishPC⟩

end Discv5.ShellReceive.X86_64.Windows
