import ImportedProofs.Discv5MessageDecrypt.ARM64.Native
import ImportedProofs.Discv5MessageDecrypt.ARM64.Guard

namespace Discv5.MessageDecrypt.ARM64

open Arm64 Crypto.ARM64.Imported Crypto.ARM64.Linked
open Crypto.HMACSHA256.ARM64 (decodedEvents)
open Crypto.Poly1305.ARM64 (checkStraightLine)

set_option maxRecDepth 12000
set_option maxHeartbeats 4500000

private def guardFirst : List Instr := guardInstructions.take 2
private def guardSecond : List Instr := (guardInstructions.drop 2).take 2
private def guardThird : List Instr := guardInstructions.drop 4

private theorem guard_first (s : State) :
    let first := runDecoded guardFirst s
    (first.pc = s.pc + 108#64 ∨ first.pc = s.pc + 8#64) ∧ first.status = s.status := by
  change let first := (execInstWithSvc noSyscalls guardInstructions[1]!
      (execInstWithSvc noSyscalls guardInstructions[0]! s));
    (first.pc = s.pc + 108#64 ∨ first.pc = s.pc + 8#64) ∧ first.status = s.status
  simp only [adjusted_effect]
  let checked := ((s.writeReg64 .x24 (sealedCount s)).setPState
    (Discv5.Model.Closer.ARM64.compareFlags (s.readReg64 .x24) (s.readReg64 .x23))).advancePC
  have operation : execInstWithSvc noSyscalls guardInstructions[1]! checked =
      if (s.readReg64 .x24).toNat < (s.readReg64 .x23).toNat
      then checked.setPC (checked.pc + 104#64) else checked.advancePC :=
    lower checked 104#64 (s.readReg64 .x24) (s.readReg64 .x23) rfl
  change let first := execInstWithSvc noSyscalls guardInstructions[1]! checked;
    (first.pc = s.pc + 108#64 ∨ first.pc = s.pc + 8#64) ∧ first.status = s.status
  simp only [operation]
  split
  · exact ⟨.inl (by change s.pc + 4#64 + 104#64 = _; bv_omega), rfl⟩
  · exact ⟨.inr (by change s.pc + 4#64 + 4#64 = _; bv_omega), rfl⟩

private theorem guard_second (s : State) :
    let second := runDecoded guardSecond s
    (second.pc = s.pc + 100#64 ∨ second.pc = s.pc + 8#64) ∧ second.status = s.status := by
  change let second := (execInstWithSvc noSyscalls guardInstructions[3]!
      (execInstWithSvc noSyscalls guardInstructions[2]! s));
    (second.pc = s.pc + 100#64 ∨ second.pc = s.pc + 8#64) ∧ second.status = s.status
  simp only [minimum_effect]
  let checked := (s.setPState (Discv5.Model.Closer.ARM64.compareFlags (s.readReg64 .x24) 17#64)).advancePC
  have operation : execInstWithSvc noSyscalls guardInstructions[3]! checked =
      if (s.readReg64 .x24).toNat < 17 then checked.setPC (checked.pc + 96#64) else checked.advancePC :=
    lower checked 96#64 (s.readReg64 .x24) 17#64 rfl
  change let second := execInstWithSvc noSyscalls guardInstructions[3]! checked;
    (second.pc = s.pc + 100#64 ∨ second.pc = s.pc + 8#64) ∧ second.status = s.status
  simp only [operation]
  split
  · exact ⟨.inl (by change s.pc + 4#64 + 96#64 = _; bv_omega), rfl⟩
  · exact ⟨.inr (by change s.pc + 4#64 + 4#64 = _; bv_omega), rfl⟩

private theorem guard_stages (s : State) :
    executeGuard s =
      let first := runDecoded guardFirst s
      if first.pc = s.pc + 108#64 then first else
        let second := runDecoded guardSecond first
        if second.pc = s.pc + 108#64 then second else runDecoded guardThird second := rfl

def guardEvents (s : State) : List InstructionObservation :=
  let first := runDecoded guardFirst s
  let firstEvents := decodedEvents guardFirst s
  if first.pc = s.pc + 108#64 then firstEvents else
    let second := runDecoded guardSecond first
    let secondEvents := firstEvents ++ decodedEvents guardSecond first
    if second.pc = s.pc + 108#64 then secondEvents else secondEvents ++ decodedEvents guardThird second

set_option linter.unusedSimpArgs false in
theorem guard_events_public {s t : State} (pc : s.pc = t.pc) (sp : s.sp = t.sp)
    (packet : s.readReg64 .x24 = t.readReg64 .x24)
    (header : s.readReg64 .x23 = t.readReg64 .x23) :
    guardEvents s = guardEvents t := by
  simp (config := {decide := true}) [State.readReg64, RegFile.read] at packet header
  by_cases first : ConditionHolds .CC (AddWithCarry64 (t.regs.regs 24#5) (~~~t.regs.regs 23#5) true).2 = true
  all_goals
    simp (config := {decide := true}) [guardEvents, guardFirst, guardSecond, guardThird, guardInstructions,
      decodedEvents, runDecoded, instructionObservation, dataAccesses, Crypto.ChaCha20.ARM64.execute,
      execInstWithSvc, execAddSubShift, execAddSubImm, evalAddSub, shiftVal, shift64,
      State.readReg64, State.readReg, State.writeReg64, State.writeReg, State.setPState, State.advancePC,
      State.setPC, RegFile.read, RegFile.write, execMoveWide, pc, sp, packet, header,
      first, BitVec.add_assoc]
  all_goals
    split <;> simp_all
  split <;> simp_all

theorem guard_observed {base copy gcm : BitVec 64} {calls : CallWords} {s : State}
    (pc : s.pc = base + 60#64) (loaded : (program base calls).CodeLoaded s.mem)
    (live : s.status = .Running) :
    ∃ events, LinkedExecution (imageAt base copy gcm calls) s events (executeGuard s) ∧
      events.length ≤ 7 ∧ events = guardEvents s := by
  let first := runDecoded guardFirst s
  unfold guardEvents
  have firstStatus := (guard_first s).2.trans live
  have firstRun := wrapper_observed_fragment (copy := copy) (gcm := gcm)
    (off := 60) (code := guardFirst) (show checkStraightLine (wrapper calls) 60 guardFirst = true from rfl)
    pc loaded firstStatus
  change LinkedExecution (imageAt base copy gcm calls) s (decodedEvents guardFirst s) first at firstRun
  let one := decodedEvents guardFirst s
  rw [guard_stages]
  change ∃ events, LinkedExecution (imageAt base copy gcm calls) s events
    (if first.pc = s.pc + 108#64 then first else _) ∧ _
  split
  · rename_i early
    exact ⟨one, firstRun, by change 2 ≤ 7; decide, by rw [if_pos early]⟩
  · rename_i continueFirst
    have firstPC : first.pc = base + 68#64 := by
      rcases (guard_first s).1 with early | next
      · exact False.elim (continueFirst early)
      · change first.pc = _ at next
        rw [next, pc]
        bv_omega
    let second := runDecoded guardSecond first
    have secondStatus := (guard_second first).2.trans firstStatus
    have secondRun := wrapper_observed_fragment (copy := copy) (gcm := gcm)
      (off := 68) (code := guardSecond) (show checkStraightLine (wrapper calls) 68 guardSecond = true from rfl)
      firstPC (firstRun.keeps_code loaded) secondStatus
    change LinkedExecution (imageAt base copy gcm calls) first (decodedEvents guardSecond first) second at secondRun
    let two := decodedEvents guardSecond first
    change ∃ events, LinkedExecution (imageAt base copy gcm calls) s events
      (if second.pc = s.pc + 108#64 then second else _) ∧ _
    split
    · rename_i early
      exact ⟨one ++ two, firstRun.append secondRun, by change 4 ≤ 7; decide, by rw [if_neg continueFirst, if_pos early]⟩
    · rename_i continueSecond
      have secondPC : second.pc = base + 76#64 := by
        rcases (guard_second first).1 with early | next
        · change second.pc = _ at early
          rw [firstPC] at early
          have same : base + 68#64 + 100#64 = s.pc + 108#64 := by rw [pc]; bv_omega
          exact False.elim (continueSecond (early.trans same))
        · change second.pc = _ at next
          rw [next, firstPC]
          bv_omega
      have thirdStatus : (runDecoded guardThird second).status = .Running := by
        have final := (executeGuard_result s).2.2.2.1.trans live
        rw [guard_stages] at final
        change (if first.pc = s.pc + 108#64 then first else
          if second.pc = s.pc + 108#64 then second else runDecoded guardThird second).status = .Running at final
        rwa [if_neg continueFirst, if_neg continueSecond] at final
      have thirdRun := wrapper_observed_fragment (copy := copy) (gcm := gcm)
        (off := 76) (code := guardThird) (show checkStraightLine (wrapper calls) 76 guardThird = true from rfl)
        secondPC (secondRun.keeps_code (firstRun.keeps_code loaded)) thirdStatus
      let three := decodedEvents guardThird second
      exact ⟨one ++ two ++ three, (firstRun.append secondRun).append thirdRun, by change 7 ≤ 7; decide, by rw [if_neg continueFirst, if_neg continueSecond]⟩

theorem guard_native {base copy gcm : BitVec 64} {calls : CallWords} {s : State}
    (pc : s.pc = base + 60#64) (loaded : (program base calls).CodeLoaded s.mem)
    (live : s.status = .Running) :
    ∃ events, LinkedExecution (imageAt base copy gcm calls) s events (executeGuard s) ∧
      events.length ≤ 7 := by
  obtain ⟨events, run, size, _⟩ := guard_observed (copy := copy) (gcm := gcm) pc loaded live
  exact ⟨events, run, size⟩

theorem guard_keeps_registers (s : State) :
    Crypto.AES128CTR.ARM64.RegisterFrame (fun n => decide (n ≠ 9 ∧ n ≠ 24)) s (executeGuard s) := by
  let first := runDecoded guardFirst s
  let second := runDecoded guardSecond first
  have keepsFirst := Crypto.AES128CTR.ARM64.decoded_register_frame
    (fun n => decide (n ≠ 9 ∧ n ≠ 24)) guardFirst s (by decide +kernel)
  have keepsSecond := Crypto.AES128CTR.ARM64.decoded_register_frame
    (fun n => decide (n ≠ 9 ∧ n ≠ 24)) guardSecond first (by decide +kernel)
  have keepsThird := Crypto.AES128CTR.ARM64.decoded_register_frame
    (fun n => decide (n ≠ 9 ∧ n ≠ 24)) guardThird second (by decide +kernel)
  rw [guard_stages]
  change Crypto.AES128CTR.ARM64.RegisterFrame _ s
    (if first.pc = s.pc + 108#64 then first else if second.pc = s.pc + 108#64 then second
      else runDecoded guardThird second)
  split
  · exact keepsFirst
  · split
    · exact keepsFirst.trans keepsSecond
    · exact keepsFirst.trans (keepsSecond.trans keepsThird)

private def remapFirst : List Instr := remapInstructions.take 2
private def remapLast : List Instr := remapInstructions.drop 2

private theorem remap_first (s : State) :
    let first := runDecoded remapFirst s
    (first.pc = s.pc + 12#64 ∨ first.pc = s.pc + 8#64) ∧ first.status = s.status := by
  let cmp := (s.setPState (Discv5.Model.Closer.ARM64.compareFlags (s.readReg64 .x0) 3#64)).advancePC
  change let first := (if !cmp.pstate.z then cmp.setPC (s.pc + 4#64 + 8#64) else cmp.advancePC);
    (first.pc = s.pc + 12#64 ∨ first.pc = s.pc + 8#64) ∧ first.status = s.status
  split
  · exact ⟨.inl (by change s.pc + 4#64 + 8#64 = _; bv_omega), rfl⟩
  · exact ⟨.inr (by change s.pc + 4#64 + 4#64 = _; bv_omega), rfl⟩

def remapEvents (s : State) : List InstructionObservation :=
  let first := runDecoded remapFirst s
  let events := decodedEvents remapFirst s
  if first.pc = s.pc + 12#64 then events else events ++ decodedEvents remapLast first

set_option linter.unusedSimpArgs false in
theorem remap_events_public {s t : State} (pc : s.pc = t.pc) (sp : s.sp = t.sp)
    (result : s.readReg64 .x0 = t.readReg64 .x0) : remapEvents s = remapEvents t := by
  simp (config := {decide := true}) [State.readReg64, RegFile.read] at result
  simp (config := {decide := true}) [remapEvents, remapFirst, remapLast, remapInstructions,
    decodedEvents, runDecoded, instructionObservation, dataAccesses, Crypto.ChaCha20.ARM64.execute,
    execInstWithSvc, execAddSubImm, evalAddSub, State.readReg64, State.readReg, State.writeReg64,
    State.writeReg, State.setPState, State.advancePC, State.setPC, RegFile.read, RegFile.write,
    execMoveWide, pc, sp, result, BitVec.add_assoc]
  split <;> simp_all

theorem remap_observed {base copy gcm : BitVec 64} {calls : CallWords} {s : State}
    (pc : s.pc = base + 156#64) (loaded : (program base calls).CodeLoaded s.mem)
    (live : s.status = .Running) :
    ∃ events, LinkedExecution (imageAt base copy gcm calls) s events (executeRemap s) ∧
      events.length ≤ 3 ∧ events = remapEvents s := by
  unfold remapEvents
  let first := runDecoded remapFirst s
  have firstStatus := (remap_first s).2.trans live
  have firstRun := wrapper_observed_fragment (copy := copy) (gcm := gcm)
    (off := 156) (code := remapFirst) (show checkStraightLine (wrapper calls) 156 remapFirst = true from rfl)
    pc loaded firstStatus
  change LinkedExecution (imageAt base copy gcm calls) s (decodedEvents remapFirst s) first at firstRun
  let one := decodedEvents remapFirst s
  change ∃ events, LinkedExecution (imageAt base copy gcm calls) s events
    (if first.pc = s.pc + 12#64 then first else runDecoded remapLast first) ∧ _
  split
  · rename_i early
    exact ⟨one, firstRun, by change 2 ≤ 3; decide, by rw [if_pos early]⟩
  · rename_i continueFirst
    have firstPC : first.pc = base + 164#64 := by
      rcases (remap_first s).1 with early | next
      · exact False.elim (continueFirst early)
      · change first.pc = _ at next
        rw [next, pc]
        bv_omega
    have lastStatus : (runDecoded remapLast first).status = .Running := firstStatus
    have secondRun := wrapper_observed_fragment (copy := copy) (gcm := gcm)
      (off := 164) (code := remapLast) (show checkStraightLine (wrapper calls) 164 remapLast = true from rfl)
      firstPC (firstRun.keeps_code loaded) lastStatus
    exact ⟨one ++ decodedEvents remapLast first, firstRun.append secondRun,
      by change 3 ≤ 3; decide, by rw [if_neg continueFirst]⟩

theorem remap_native {base copy gcm : BitVec 64} {calls : CallWords} {s : State}
    (pc : s.pc = base + 156#64) (loaded : (program base calls).CodeLoaded s.mem)
    (live : s.status = .Running) :
    ∃ events, LinkedExecution (imageAt base copy gcm calls) s events (executeRemap s) ∧
      events.length ≤ 3 := by
  obtain ⟨events, run, size, _⟩ := remap_observed (copy := copy) (gcm := gcm) pc loaded live
  exact ⟨events, run, size⟩

end Discv5.MessageDecrypt.ARM64
