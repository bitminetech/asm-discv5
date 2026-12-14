import ImportedProofs.Discv5ENRDecode.ARM64RLPReturn

namespace Discv5.ENRDecode.ARM64
open Arm64 Image

set_option maxRecDepth 8192

/-- The three instructions after signature verification reject a nonzero API status before
reading the validity word. -/
theorem verifyReturnGate {base : BitVec 64} {target : Callee → BitVec 64} {s : State}
    (pc : s.pc = base + 0x47c) (live : s.status = .Running)
    (loaded : (program base target).CodeLoaded s.mem) :
    ∃ t, Steps (program base target) s t ∧ t.mem = s.mem ∧ t.sp = s.sp ∧ t.status = .Running ∧
      t.readReg64 .x0 = 4 ∧ t.readReg64 .x20 = s.readReg64 .x20 ∧
      t.pc = base + (if s.readReg64 .x0 = 0 then 0x488 else 0x494) := by
  let a := (s.writeReg64 .x9 (s.readReg64 .x0)).advancePC
  let b := (a.writeReg64 .x0 4).advancePC
  let t := b.setPC (base + (if s.readReg64 .x0 = 0 then 0x488 else 0x494))
  have wa : instruction base target 287 = some (.logicalShift .W64 .ORR .x9 .xzr .x0 .LSL 0) := by
    rw [fixedInstruction (by decide)]; decide +kernel
  have wb : instruction base target 288 = some (.moveWide .W64 .MOVZ .x0 4 0) := by
    rw [fixedInstruction (by decide)]; decide +kernel
  have wt : instruction base target 289 = some (.cbz .W64 true .x9 0x10) := by
    rw [fixedInstruction (by decide)]; decide +kernel
  have apc : a.pc = base + 0x480 := by simp [a, pc, BitVec.add_assoc]
  have bpc : b.pc = base + 0x484 := by simp [b, apc, BitVec.add_assoc]
  have sa : Step (program base target) s a := by
    have step := stepLoaded (by decide) wa pc loaded live
    simpa [Program.evalInst, execInstWithSvc, execLogicalShift, evalLogical, shiftVal, shift64,
      State.readReg, State.writeReg, a, Reg.x9, Reg.x0] using step
  have sb : Step (program base target) a b := stepLoaded (by decide) wb apc loaded live
  have saved : b.readReg64 .x9 = s.readReg64 .x0 := by simp [b, a, Reg.x0, Reg.x9]
  have st : Step (program base target) b t := by
    have step := stepLoaded (by decide) wt bpc (show (program base target).CodeLoaded b.mem from loaded)
      (show b.status = .Running from live)
    by_cases ok : s.readReg64 .x0 = 0#64
    · simpa [Program.evalInst, execInstWithSvc, State.readReg, saved, bpc, ok, t, State.advancePC, BitVec.add_assoc] using step
    · simpa [Program.evalInst, execInstWithSvc, State.readReg, saved, bpc, ok, t, State.advancePC, BitVec.add_assoc] using step
  refine ⟨t, .step sa (.step sb (.step st (.refl t))), rfl, rfl, live, by change b.readReg64 .x0 = _; simp [b, Reg.x0], ?_, rfl⟩
  change b.readReg64 .x20 = s.readReg64 .x20
  simp (config := {decide := true}) [b, a, Reg.x0, Reg.x9, Reg.x20]


/-- The validity word is read only after the verification API succeeds.
The ENR status is zero exactly when this word is nonzero. -/
theorem verifyValidWord {base : BitVec 64} {target : Callee → BitVec 64} {s : State}
    (pc : s.pc = base + 0x488) (live : s.status = .Running)
    (loaded : (program base target).CodeLoaded s.mem) (code : s.readReg64 .x0 = 4)
    (read : s.mem.canRead (s.readReg64 .x20 + 472#64) 8 = true) :
    ∃ t, Steps (program base target) s t ∧ t.mem = s.mem ∧ t.sp = s.sp ∧ t.status = .Running ∧
      t.pc = base + 0x494 ∧
      t.readReg64 .x0 = (if s.mem.read64 (s.readReg64 .x20 + 472#64) = 0 then 4 else 0) := by
  let valid := s.mem.read64 (s.readReg64 .x20 + 472#64)
  let a := (s.writeReg64 .x9 valid).advancePC
  have wa : instruction base target 290 = some (.ldr .W64 .X64 false .x9 (.Offset .x20 472)) := by
    rw [fixedInstruction (by decide)]; decide +kernel
  have wb : instruction base target 291 = some (.cbz .W64 false .x9 8) := by
    rw [fixedInstruction (by decide)]; decide +kernel
  have wc : instruction base target 292 = some (.moveWide .W64 .MOVZ .x0 0 0) := by
    rw [fixedInstruction (by decide)]; decide +kernel
  have apc : a.pc = base + 0x48c := by simp [a, pc, BitVec.add_assoc]
  have sa : Step (program base target) s a := by
    have eval : (program base target).evalInst (.ldr .W64 .X64 false .x9 (.Offset .x20 472)) s = a := by
      simp [Program.evalInst, execInstWithSvc, execLdr, evalAddrMode, checkAddrSPAligned,
        checkRegSPAligned, AddrMode.baseReg, MemWidth.bytes, Memory.readSized, State.writeReg,
        Reg.x20, Reg.x9]
      rw [show s.mem.canRead (s.readReg64 .x20 + 472#64) 8 = true from read]
      rfl
    exact eval ▸ stepLoaded (by decide) wa pc loaded live
  have a9 : a.readReg64 .x9 = valid := by simp [a, Reg.x9]
  have a0 : a.readReg64 .x0 = 4 := by simpa [a, Reg.x0, Reg.x9] using code
  have branch := stepLoaded (by decide) wb apc
    (show (program base target).CodeLoaded a.mem from loaded) (show a.status = .Running from live)
  by_cases zero : valid = 0#64
  · let t := a.setPC (base + 0x494)
    have st : Step (program base target) a t := by
      simpa [Program.evalInst, execInstWithSvc, State.readReg, a9, zero, apc, t, BitVec.add_assoc] using branch
    exact ⟨t, .step sa (.step st (.refl t)), rfl, rfl, live, rfl,
      a0.trans (if_pos zero).symm⟩
  · let b := a.advancePC
    let t := (b.writeReg64 .x0 0).advancePC
    have sb : Step (program base target) a b := by
      simpa [Program.evalInst, execInstWithSvc, State.readReg, a9, zero, b] using branch
    have bpc : b.pc = base + 0x490 := by simp [b, apc, BitVec.add_assoc]
    have st : Step (program base target) b t := stepLoaded (by decide) wc bpc loaded live
    exact ⟨t, .step sa (.step sb (.step st (.refl t))), rfl, rfl, live,
      by simp [t, bpc, BitVec.add_assoc], by
        change t.readReg64 .x0 = (if valid = 0#64 then 4 else 0)
        rw [if_neg zero]
        simp [t, Reg.x0]⟩

/-- After the checked verification call, use the validity word only on
API success and return through the caller's original saved frame. -/
theorem finishVerification {base : BitVec 64} {target : Callee → BitVec 64}
    {initial s : State}
    (pc : s.pc = base + 0x47c) (live : s.status = .Running)
    (loaded : (program base target).CodeLoaded s.mem)
    (validRead : s.readReg64 .x0 = 0 →
      s.mem.canRead (s.readReg64 .x20 + 472#64) 8 = true)
    (sp : s.sp = frameBase initial) (aligned : s.spAligned = true)
    (read : ∀ i, i + 8 ≤ 96 → s.mem.canRead (s.sp + BitVec.ofNat 64 i) 8 = true)
    (saved : ∀ i < 96,
      s.mem.read8 (s.sp + BitVec.ofNat 64 i) =
        (initial.mem.writeBytes (frameBase initial) (Discv5.Bucket.ARM64.savedBytes initial 6)).read8
          (frameBase initial + BitVec.ofNat 64 i)) :
    ∃ out, Steps (program base target) s out ∧ out.pc = initial.readReg64 .lr ∧
      out.sp = initial.sp ∧ out.status = .Running ∧ out.mem = s.mem ∧
      out.readReg64 .x0 = (if s.readReg64 .x0 = 0 ∧
        s.mem.read64 (s.readReg64 .x20 + 472#64) ≠ 0 then 0 else 4) ∧
      ∀ i < 6, out.readReg64 (Discv5.Bucket.ARM64.saveOrder i).1 =
          initial.readReg64 (Discv5.Bucket.ARM64.saveOrder i).1 ∧
        out.readReg64 (Discv5.Bucket.ARM64.saveOrder i).2 =
          initial.readReg64 (Discv5.Bucket.ARM64.saveOrder i).2 := by
  obtain ⟨check, steps, mem, stack, run, status, x20, checkPC⟩ := verifyReturnGate pc live loaded
  let result : BitVec 64 := if s.readReg64 .x0 = 0 ∧
    s.mem.read64 (s.readReg64 .x20 + 472#64) ≠ 0 then 0 else 4
  have reaches : ∃ e, Steps (program base target) s e ∧ e.mem = s.mem ∧ e.sp = s.sp ∧
      e.status = .Running ∧ e.pc = base + 0x494 ∧ e.readReg64 .x0 = result := by
    by_cases ok : s.readReg64 .x0 = 0
    · rw [if_pos ok] at checkPC
      have grant : check.mem.canRead (check.readReg64 .x20 + 472#64) 8 = true := by
        rw [x20, mem]; exact validRead ok
      obtain ⟨e, tail, eMem, eSP, eRun, ePC, eStatus⟩ :=
        verifyValidWord checkPC run (mem.symm ▸ loaded) status grant
      refine ⟨e, appendSteps steps tail, eMem.trans mem, eSP.trans stack, eRun, ePC, ?_⟩
      rw [eStatus, mem, x20]
      by_cases zero : s.mem.read64 (s.readReg64 .x20 + 472#64) = 0
      · exact (if_pos zero).trans (if_neg (fun h => h.2 zero)).symm
      · exact (if_neg zero).trans (if_pos ⟨ok, zero⟩).symm
    · refine ⟨check, steps, mem, stack, run, checkPC.trans (congrArg (base + ·) (if_neg ok)), ?_⟩
      exact status.trans (if_neg (fun h => ok h.1)).symm
  obtain ⟨e, path, eMem, eSP, eRun, ePC, eStatus⟩ := reaches
  have eRead : ∀ i, i + 8 ≤ 96 → e.mem.canRead (e.sp + BitVec.ofNat 64 i) 8 = true := by
    rw [eMem, eSP]; exact read
  have eSaved : ∀ i < 96,
      e.mem.read8 (e.sp + BitVec.ofNat 64 i) =
        (initial.mem.writeBytes (frameBase initial) (Discv5.Bucket.ARM64.savedBytes initial 6)).read8
          (frameBase initial + BitVec.ofNat 64 i) := by
    rw [eMem, eSP]; exact saved
  obtain ⟨out, tail, link, outSP, outRun, outStatus, outMem, regs⟩ := returnSavedFrame
    ePC eRun (eMem.symm ▸ loaded) (eSP.trans sp)
    (by simpa only [State.spAligned, eSP] using aligned) eRead eSaved
  exact ⟨out, appendSteps path tail, link, outSP, outRun, outMem.trans eMem,
    outStatus.trans eStatus, regs⟩

end Discv5.ENRDecode.ARM64
