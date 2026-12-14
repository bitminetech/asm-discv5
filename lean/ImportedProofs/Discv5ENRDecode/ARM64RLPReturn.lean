import ImportedProofs.Discv5ENRDecode.ARM64ShortScratch

namespace Discv5.ENRDecode.ARM64
open Arm64 Image

/-- The three instructions after the parser call select the invalid-record
epilogue for any nonzero RLP status, without accessing the item table. -/
theorem rlpReturnGate {base : BitVec 64} {target : Callee → BitVec 64} {s : State}
    (pc : s.pc = base + 0x78) (live : s.status = .Running)
    (loaded : (program base target).CodeLoaded s.mem) :
    ∃ t, Steps (program base target) s t ∧ t.mem = s.mem ∧ t.sp = s.sp ∧ t.status = .Running ∧
      t.readReg64 .x0 = 4 ∧ t.readReg64 .x20 = s.readReg64 .x20 ∧
      t.pc = base + (if s.readReg64 .x0 = 0 then 0x84 else 0x494) ∧
      (∀ r : BitVec 5, 19 ≤ r.toNat → r.toNat ≤ 22 → t.regs.read r = s.regs.read r) := by
  let a := (s.writeReg64 .x9 (s.readReg64 .x0)).advancePC
  let b := (a.writeReg64 .x0 4).advancePC
  let t := b.setPC (base + (if s.readReg64 .x0 = 0 then 0x84 else 0x494))
  have wa : instruction base target 30 = some (.logicalShift .W64 .ORR .x9 .xzr .x0 .LSL 0) := by
    rw [fixedInstruction (by decide)]; decide +kernel
  have wb : instruction base target 31 = some (.moveWide .W64 .MOVZ .x0 4 0) := by
    rw [fixedInstruction (by decide)]; decide +kernel
  have wt : instruction base target 32 = some (.cbz .W64 true .x9 0x414) := by
    rw [fixedInstruction (by decide)]; decide +kernel
  have apc : a.pc = base + 0x7c := by simp [a, pc, BitVec.add_assoc]
  have bpc : b.pc = base + 0x80 := by simp [b, apc, BitVec.add_assoc]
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
  refine ⟨t, .step sa (.step sb (.step st (.refl t))), rfl, rfl, live, by change b.readReg64 .x0 = _; simp [b, Reg.x0], ?_, rfl, ?_⟩
  · change b.readReg64 .x20 = s.readReg64 .x20
    simp (config := {decide := true}) [b, a, Reg.x0, Reg.x9, Reg.x20]
  · intro r lower _
    have n0 : r ≠ 0#5 := fun h => (by decide : ¬ 19 ≤ (0#5).toNat) (h ▸ lower)
    have n9 : r ≠ 9#5 := fun h => (by decide : ¬ 19 ≤ (9#5).toNat) (h ▸ lower)
    change ((s.regs.write 9#5 (s.readReg64 .x0)).write 0#5 4).read r = s.regs.read r
    simp (config := {decide := true}) [RegFile.read, RegFile.write, n0, n9]

set_option maxRecDepth 8192 in
/-- The ordinary ENR epilogue returns with the status already selected by
the caller, through the original link with the saved frame restored. -/
theorem returnSavedFrame {base : BitVec 64} {target : Callee → BitVec 64}
    {initial epilogue : State}
    (pc : epilogue.pc = base + 0x494) (live : epilogue.status = .Running)
    (loaded : (program base target).CodeLoaded epilogue.mem)
    (sp : epilogue.sp = frameBase initial) (aligned : epilogue.spAligned = true)
    (read : ∀ i, i + 8 ≤ 96 → epilogue.mem.canRead (epilogue.sp + BitVec.ofNat 64 i) 8 = true)
    (saved : ∀ i < 96,
      epilogue.mem.read8 (epilogue.sp + BitVec.ofNat 64 i) =
        (initial.mem.writeBytes (frameBase initial) (Discv5.Bucket.ARM64.savedBytes initial 6)).read8
          (frameBase initial + BitVec.ofNat 64 i)) :
    ∃ out, Steps (program base target) epilogue out ∧ out.pc = initial.readReg64 .lr ∧
      out.sp = initial.sp ∧ out.status = .Running ∧ out.readReg64 .x0 = epilogue.readReg64 .x0 ∧
      out.mem = epilogue.mem ∧
      ∀ i < 6, out.readReg64 (Discv5.Bucket.ARM64.saveOrder i).1 =
          initial.readReg64 (Discv5.Bucket.ARM64.saveOrder i).1 ∧
        out.readReg64 (Discv5.Bucket.ARM64.saveOrder i).2 =
          initial.readReg64 (Discv5.Bucket.ARM64.saveOrder i).2 := by
  obtain ⟨out, rest, unchanged, osp, orun, opc, ox0, regs⟩ := restoreFrame pc live loaded aligned read
  have word (i : Nat) (fit : i + 8 ≤ 96) :
      epilogue.mem.read64 (epilogue.sp + BitVec.ofNat 64 i) =
        (initial.mem.writeBytes (frameBase initial) (Discv5.Bucket.ARM64.savedBytes initial 6)).read64
          (frameBase initial + BitVec.ofNat 64 i) := by
    have lane (k : Nat) (hk : k < 8) :
        epilogue.mem.read8 (epilogue.sp + BitVec.ofNat 64 i + BitVec.ofNat 64 k) =
          (initial.mem.writeBytes (frameBase initial) (Discv5.Bucket.ARM64.savedBytes initial 6)).read8
            (frameBase initial + BitVec.ofNat 64 i + BitVec.ofNat 64 k) := by
      rw [BitVec.add_assoc, BitVec.add_assoc, ← BitVec.ofNat_add]
      exact saved (i + k) (by omega)
    simp only [Memory.read64]
    rw [lane 0 (by decide), lane 1 (by decide), lane 2 (by decide), lane 3 (by decide),
      lane 4 (by decide), lane 5 (by decide), lane 6 (by decide), lane 7 (by decide)]
  refine ⟨out, rest, ?_, ?_, orun, ox0, unchanged, ?_⟩
  · rw [opc]
    have link := (savedFrameWord initial 0 (by decide)).2
    change _ = initial.readReg64 .lr at link
    simpa using (word 8 (by decide)).trans (by simpa using link)
  · rw [osp, sp, frameBase]
    exact BitVec.sub_add_cancel _ _
  · intro i fit
    obtain ⟨first, second⟩ := regs i fit
    obtain ⟨left, right⟩ := savedFrameWord initial i fit
    rw [word (16 * i) (by omega)] at first
    rw [show epilogue.sp + BitVec.ofNat 64 (16 * i) + 8 =
      epilogue.sp + BitVec.ofNat 64 (16 * i + 8) by rw [BitVec.ofNat_add, BitVec.add_assoc]; rfl,
      word (16 * i + 8) (by omega), BitVec.ofNat_add, ← BitVec.add_assoc] at second
    exact ⟨first.trans left, second.trans right⟩

set_option maxRecDepth 8192 in
/-- A parser failure uses the ordinary ENR epilogue. It adds no memory
writes and returns through the original link with the saved frame restored. -/
theorem rejectRLP {base : BitVec 64} {target : Callee → BitVec 64}
    {initial parserResult : State}
    (prefixPath : Steps (program base target) initial parserResult)
    (pc : parserResult.pc = base + 0x78) (live : parserResult.status = .Running)
    (nonzero : parserResult.readReg64 .x0 ≠ 0)
    (loaded : (program base target).CodeLoaded parserResult.mem)
    (sp : parserResult.sp = frameBase initial) (aligned : parserResult.spAligned = true)
    (read : ∀ i, i + 8 ≤ 96 → parserResult.mem.canRead (parserResult.sp + BitVec.ofNat 64 i) 8 = true)
    (saved : ∀ i < 96,
      parserResult.mem.read8 (parserResult.sp + BitVec.ofNat 64 i) =
        (initial.mem.writeBytes (frameBase initial) (Discv5.Bucket.ARM64.savedBytes initial 6)).read8
          (frameBase initial + BitVec.ofNat 64 i)) :
    ∃ out, Steps (program base target) initial out ∧ out.pc = initial.readReg64 .lr ∧
      out.sp = initial.sp ∧ out.status = .Running ∧ out.readReg64 .x0 = 4 ∧
      out.mem = parserResult.mem ∧
      ∀ i < 6, out.readReg64 (Discv5.Bucket.ARM64.saveOrder i).1 =
          initial.readReg64 (Discv5.Bucket.ARM64.saveOrder i).1 ∧
        out.readReg64 (Discv5.Bucket.ARM64.saveOrder i).2 =
          initial.readReg64 (Discv5.Bucket.ARM64.saveOrder i).2 := by
  obtain ⟨epilogue, gate, memory, esp, erun, code, _, epc, _⟩ := rlpReturnGate pc live loaded
  rw [if_neg nonzero] at epc
  have eread : ∀ i, i + 8 ≤ 96 → epilogue.mem.canRead (epilogue.sp + BitVec.ofNat 64 i) 8 = true := by
    rw [memory, esp]; exact read
  have ebytes : ∀ i < 96,
      epilogue.mem.read8 (epilogue.sp + BitVec.ofNat 64 i) =
        (initial.mem.writeBytes (frameBase initial) (Discv5.Bucket.ARM64.savedBytes initial 6)).read8
          (frameBase initial + BitVec.ofNat 64 i) := by
    rw [memory, esp]; exact saved
  obtain ⟨out, rest, link, osp, orun, status, unchanged, regs⟩ := returnSavedFrame epc erun
    (memory.symm ▸ loaded) (esp.trans sp)
    (by simpa only [State.spAligned, esp] using aligned) eread ebytes
  exact ⟨out, appendSteps (appendSteps prefixPath gate) rest, link, osp, orun,
    status.trans code, unchanged.trans memory, regs⟩

end Discv5.ENRDecode.ARM64
