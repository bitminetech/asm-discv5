import Proofs.Discv5ShellNowARM64SystemEpilogue

namespace Discv5.ShellNow.ARM64.System

open Arm64 Discv5.Baseline

set_option maxRecDepth 7500
set_option maxHeartbeats 3500000

def trace (target : Target) (api : Address) (s : State) : List Observation :=
  prologueTrace s ++ (callTrace target api s ++ (adjustTrace target s ++ epilogueTrace target s))

theorem execute {target : Target} {api : Address} {s : State} (c : Completion)
    (entry : Entry target api s) :
    Returned target s.pc api (continuation s) c s (trace target api s) (epilogueState target api c s) := by
  have run := (prologue (c := c) entry).append ((call c entry).append
    ((summarize c entry).append (epilogue c entry)))
  exact run.finish rfl

theorem trace_length (target : Target) (api : Address) (s : State) :
    (trace target api s).length ≤ observationBound target := by
  cases target
  · change 21 ≤ 21; decide +kernel
  · change 19 ≤ 19; decide +kernel

theorem trace_calls (target : Target) (api : Address) (s : State) :
    (trace target api s).filterMap Observation.call = [clockCall target] := by cases target <;> rfl

theorem trace_public {target : Target} {api other : Address} {s u : State}
    (same : SamePublic api other s u) : trace target api s = trace target other u := by
  obtain ⟨pc, sp, _, whereAt⟩ := same
  simp only [trace, prologueTrace, callTrace, prepareTrace, adjustTrace, epilogueTrace, importTrace, output, stack, pc, sp, whereAt]

theorem terminal_result (target : Target) (api : Address) (c : Completion) (s : State) :
    (epilogueState target api c s).readReg64 .x0 = result target c.value := by
  change (summary target api c s).readReg64 .x0 = _
  exact narrowed target api c s

theorem terminal_frame (target : Target) (api : Address) (c : Completion) (s : State) :
    OutsideFrame s (epilogueState target api c s) target := by
  cases target
  · exact (output_frame s c.value).1
  · exact (frame_saved s 4 (by decide)).1

theorem terminal_effects (target : Target) (api : Address) (c : Completion) (s : State) :
    Effects s (epilogueState target api c s) := by cases target <;> rfl

set_option linter.unusedSimpArgs false in
private theorem read_other (s : State) (w r : BitVec 5) (v : Address) (different : r ≠ w) :
    (s.writeReg64 (.gpr w) v).regs.read r = s.regs.read r := by
  by_cases ignored : (w == 31#5) = true
  · simp only [State.writeReg64, ignored, if_true]
  · simp only [State.writeReg64, ignored, Bool.false_eq_true, if_false, RegFile.read, RegFile.write, different]

private theorem read_setPC (s : State) (pc : Address) (r : BitVec 5) :
    (s.setPC pc).regs.read r = s.regs.read r := rfl

private theorem read_advance (s : State) (r : BitVec 5) :
    s.advancePC.regs.read r = s.regs.read r := rfl

private theorem read_stack_write (s : State) (p : Address) (r : BitVec 5) :
    (s.writeReg64 .sp p).regs.read r = s.regs.read r := rfl

private theorem read_saved_sp (s : State) (r : BitVec 5) (h29 : r ≠ 29#5) :
    (saved s 4).regs.read r = s.regs.read r := by
  unfold saved
  rw [read_setPC, read_other _ 29 r _ h29]
  rfl

private theorem read_stateFor (target : Target) (c : Completion) (u : State)
    (r : BitVec 5) (h0 : r ≠ 0#5) :
    (c.stateFor target u).regs.read r = (c.state u).regs.read r := by
  cases target
  · change ((c.state u).writeReg64 (.gpr (0#5)) (c.scratch 0)).regs.read r = _
    exact read_other _ 0 r _ h0
  · rfl

private theorem read_resumed (target : Target) (api : Address) (c : Completion) (s : State)
    (r : BitVec 5) (kept : 18 ≤ r.toNat) (h29 : r ≠ 29#5) (h30 : r ≠ 30#5) :
    (resumed target api c s).regs.read r = s.regs.read r := by
  have h0 : r ≠ 0#5 := by intro h; subst r; contradiction
  have h16 : r ≠ 16#5 := by intro h; subst r; contradiction
  have hsmall : ¬ r.toNat < 18 := by omega
  rw [resumed, read_stateFor _ _ _ _ h0]
  change (if r = 0#5 then c.value else if r.toNat < 18 ∨ r = 30#5 then c.scratch r
    else (importedCall target api s (atThunk target s)).regs.read r) = _
  rw [if_neg h0, if_neg (not_or.mpr ⟨hsmall, h30⟩)]
  simp only [importedCall, addressLoaded, pageLoaded, atThunk, Reg.lr]
  repeat' first
    | rw [read_setPC]
    | rw [read_advance]
    | rw [read_other _ 16 r _ h16]
    | rw [read_other _ (30#5) r _ h30]
  cases target
  · change (((winAllocated s).writeReg64 (.gpr (0#5)) (output s)).setPC _).regs.read r = _
    rw [read_setPC, read_other _ (0#5) r _ h0]
    exact read_saved_sp s r h29
  · change ((saved s 4).writeReg64 (.gpr (0#5)) 4).advancePC.regs.read r = _
    rw [read_advance, read_other _ (0#5) r _ h0]
    exact read_saved_sp s r h29

private theorem read_summary (target : Target) (api : Address) (c : Completion) (s : State)
    (r : BitVec 5) (kept : 18 ≤ r.toNat) (h29 : r ≠ 29#5) (h30 : r ≠ 30#5) :
    (summary target api c s).regs.read r = s.regs.read r := by
  cases target
  · have h0 : r ≠ 0#5 := by intro h; subst r; contradiction
    have h9 : r ≠ 9#5 := by intro h; subst r; contradiction
    simp only [summary, winSummary, winQuotient, winDenominator, winLoad, Reg.x0]
    repeat' first
      | rw [read_setPC]
      | rw [read_advance]
      | rw [read_stack_write]
      | rw [read_other _ (0#5) r _ h0]
      | rw [read_other _ 9 r _ h9]
    exact read_resumed .windows api c s r kept h29 h30
  · have h0 : r ≠ 0#5 := by intro h; subst r; contradiction
    have h9 : r ≠ 9#5 := by intro h; subst r; contradiction
    simp only [summary, macSummary, macHigh, macLow, Reg.x0]
    repeat' first
      | rw [read_setPC]
      | rw [read_advance]
      | rw [read_other _ (0#5) r _ h0]
      | rw [read_other _ 9 r _ h9]
    exact read_resumed .macos api c s r kept h29 h30

private theorem restore_general (s u : State) (r : BitVec 5) (keep : 18 ≤ r.toNat)
    (same : r ≠ 29#5 → r ≠ 30#5 → u.regs.read r = s.regs.read r) :
    (returned s (popPair s (popPair s (popPair s u 3) 2) 1)).regs.read r = s.regs.read r := by
  by_cases h19 : r = 19#5
  · subst r; rfl
  by_cases h20 : r = 20#5
  · subst r; rfl
  by_cases h21 : r = 21#5
  · subst r; rfl
  by_cases h22 : r = 22#5
  · subst r; rfl
  by_cases h23 : r = 23#5
  · subst r; rfl
  by_cases h24 : r = 24#5
  · subst r; rfl
  by_cases h29 : r = 29#5
  · subst r; rfl
  by_cases h30 : r = 30#5
  · subst r; rfl
  simp only [returned, popFinal, popPair, Discv5.Bucket.ARM64.saveOrder, Reg.lr]
  repeat' first
    | rw [read_setPC]
    | rw [read_advance]
    | rw [read_stack_write]
    | rw [read_other _ 29 r _ h29]
    | rw [read_other _ (30#5) r _ h30]
    | rw [read_other _ 19 r _ h19]
    | rw [read_other _ 20 r _ h20]
    | rw [read_other _ 21 r _ h21]
    | rw [read_other _ 22 r _ h22]
    | rw [read_other _ 23 r _ h23]
    | rw [read_other _ 24 r _ h24]
  exact same h29 h30

private theorem restore_vector (target : Target) (api : Address) (c : Completion) (s : State)
    (r : BitVec 5) (h8 : 8 ≤ r.toNat) (h16 : r.toNat < 16) :
    ((epilogueState target api c s).vregs.read r).truncate 64 = (s.vregs.read r).truncate 64 := by
  have preserve :
      (if 8 ≤ r.toNat ∧ r.toNat < 16 then
          (c.vectors r).extractLsb' 64 64 ++ (s.vregs.read r).truncate 64
        else c.vectors r).truncate 64 = (s.vregs.read r).truncate 64 := by
    rw [if_pos ⟨h8, h16⟩]
    exact BitVec.setWidth_append_eq_right
  cases target <;> exact preserve

theorem terminal_abi {target : Target} {api : Address} (c : Completion) {s : State}
    (entry : Entry target api s) : ABI s (epilogueState target api c s) := by
  refine ⟨rfl, ?_, rfl, ?_, restore_vector target api c s⟩
  · cases target <;> exact entry.running
  · intro r kept
    exact restore_general s _ r kept (read_summary target api c s r kept)

end Discv5.ShellNow.ARM64.System
