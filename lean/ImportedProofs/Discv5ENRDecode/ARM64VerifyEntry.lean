import ImportedProofs.Discv5ENRDecode.ARM64AuthEntry
import ImportedProofs.Discv5ENRDecode.ARM64LinkedCrypto
import ImportedProofs.Discv5MessageDecrypt.ARM64.Schedule

namespace Discv5.ENRDecode.ARM64
open Arm64 Image

set_option maxRecDepth 8192
set_option maxHeartbeats 1300000

def verifyEntry (base : BitVec 64) (target : Callee → BitVec 64) (s : State) : State :=
  let a := (s.writeReg64 .x0 (s.readReg64 .x21 + 32)).advancePC
  let b := (a.writeReg64 .x1 (s.readReg64 .x20 + 440)).advancePC
  let c := (b.writeReg64 .x2 (s.readReg64 .x20 + 8)).advancePC
  let d := (c.writeReg64 .x3 (s.readReg64 .x20 + 472)).advancePC
  (d.writeReg64 .lr (base + 0x47c)).setPC (target .verify)

theorem verifyEntry_steps {base : BitVec 64} {target : Callee → BitVec 64} {s : State}
    {imm : BitVec 26} (pc : s.pc = base + 0x468) (live : s.status = .Running)
    (loaded : (program base target).CodeLoaded s.mem)
    (disp : target .verify - (base + 0x478) = imm.signExtend 64 <<< 2) :
    Steps (program base target) s (verifyEntry base target s) := by
  let a := (s.writeReg64 .x0 (s.readReg64 .x21 + 32)).advancePC
  let b := (a.writeReg64 .x1 (s.readReg64 .x20 + 440)).advancePC
  let c := (b.writeReg64 .x2 (s.readReg64 .x20 + 8)).advancePC
  let d := (c.writeReg64 .x3 (s.readReg64 .x20 + 472)).advancePC
  let t := (d.writeReg64 .lr (d.pc + 4)).setPC (target .verify)
  have wa : instruction base target 282 = some (.addSubImm .W64 .ADD .x0 .x21 32 false) := by
    rw [fixedInstruction (by decide)]; decide +kernel
  have wb : instruction base target 283 = some (.addSubImm .W64 .ADD .x1 .x20 440 false) := by
    rw [fixedInstruction (by decide)]; decide +kernel
  have wc : instruction base target 284 = some (.addSubImm .W64 .ADD .x2 .x20 8 false) := by
    rw [fixedInstruction (by decide)]; decide +kernel
  have wd : instruction base target 285 = some (.addSubImm .W64 .ADD .x3 .x20 472 false) := by
    rw [fixedInstruction (by decide)]; decide +kernel
  have apc : a.pc = base + 0x46c := by simp [a, pc, BitVec.add_assoc]
  have bpc : b.pc = base + 0x470 := by simp [b, apc, BitVec.add_assoc]
  have cpc : c.pc = base + 0x474 := by simp [c, bpc, BitVec.add_assoc]
  have dpc : d.pc = base + 0x478 := by simp [d, cpc, BitVec.add_assoc]
  have sa : Step (program base target) s a := by
    simpa [Program.evalInst, execInstWithSvc, execAddSubImm, evalAddSub, State.readReg,
      State.writeReg, a, Crypto.ARM64.Imported.addWithCarry64_add] using stepLoaded (by decide) wa pc loaded live
  have sb : Step (program base target) a b := by
    have reg : a.readReg64 .x20 = s.readReg64 .x20 := by simp [a, Reg.x0, Reg.x20]
    simpa [Program.evalInst, execInstWithSvc, execAddSubImm, evalAddSub, State.readReg,
      State.writeReg, b, reg, Crypto.ARM64.Imported.addWithCarry64_add] using stepLoaded (by decide) wb apc loaded live
  have sc : Step (program base target) b c := by
    have reg : b.readReg64 .x20 = s.readReg64 .x20 := by simp [b, a, Reg.x0, Reg.x1, Reg.x20]
    simpa [Program.evalInst, execInstWithSvc, execAddSubImm, evalAddSub, State.readReg,
      State.writeReg, c, reg, Crypto.ARM64.Imported.addWithCarry64_add] using stepLoaded (by decide) wc bpc loaded live
  have sd : Step (program base target) c d := by
    have reg : c.readReg64 .x20 = s.readReg64 .x20 := by simp [c, b, a, Reg.x0, Reg.x1, Reg.x2, Reg.x20]
    simpa [Program.evalInst, execInstWithSvc, execAddSubImm, evalAddSub, State.readReg,
      State.writeReg, d, reg, Crypto.ARM64.Imported.addWithCarry64_add] using stepLoaded (by decide) wd cpc loaded live
  have st : Step (program base target) d t :=
    stepLinked (i := 286) (by decide) (by decide) (by decide) disp dpc loaded live
  have next : d.pc + 4#64 = base + 0x47c := by rw [dpc, BitVec.add_assoc]; rfl
  have eq : t = verifyEntry base target s :=
    congrArg (fun link => (d.writeReg64 .lr link).setPC (target .verify)) next
  exact eq ▸ .step sa (.step sb (.step sc (.step sd (.step st (.refl _)))))

open Crypto.ARM64.Imported (InstructionObservation)
open Crypto.ARM64.Linked (LinkedExecution)
open Discv5.Imported.Secp256k1Verify (Result reference)
open Discv5.Imported.Secp256k1Verify.ARM64 (CurveConstants Returned entryInput instructionBound)

private theorem verdictStatus (result : Result) (status word : BitVec 64)
    (statusEq : status = BitVec.ofNat 64 result.status)
    (wordEq : ∀ valid, result = .checked valid → word = if valid then 1 else 0) :
    (if status = 0 ∧ word ≠ 0 then (0 : BitVec 64) else 4) =
      (if result = .checked true then 0 else 4) := by
  cases result with
  | invalidKey => simp [statusEq, Result.status]
  | checked valid =>
    cases valid <;> simp [statusEq, Result.status, wordEq _ rfl]

private theorem returnedWord {e v : State} {answer : Result} {valid : Bool}
    (result : Returned e v answer) (checked : answer = .checked valid) :
    v.mem.read64 (e.readReg64 .x3) = if valid then 1 else 0 := by
  subst answer
  exact result.resultWord

/-- Execute the final linked verification and native ENR return. The
verification output word is the only supplier output consumed here. -/
theorem verifyAndReturn {base : BitVec 64} {target : Callee → BitVec 64}
    {initial s : State} {imm : BitVec 26}
    (pc : s.pc = base + 0x468) (live : s.status = .Running)
    (loaded : (program base target).CodeLoaded s.mem)
    (disp : target .verify - (base + 0x478) = imm.signExtend 64 <<< 2)
    (invoked : let e := verifyEntry base target s
      ∃ events finished, Steps (program base target) e finished ∧
        LinkedExecution (Discv5.Imported.Secp256k1Verify.ARM64.images (target .verify)) e events finished ∧
        events.length ≤ instructionBound ∧ Returned e finished (reference (entryInput e)) ∧
        (∀ event ∈ events, event.pc ≠ e.readReg64 .lr) ∧
        (finished.readReg64 .x0 = 0 → finished.mem.canRead (e.readReg64 .x3) 8 = true))
    (sp : s.sp = frameBase initial) (aligned : s.spAligned = true)
    (read : ∀ i, i + 8 ≤ 96 → s.mem.canRead (s.sp + BitVec.ofNat 64 i) 8 = true)
    (saved : ∀ i < 96,
      s.mem.read8 (s.sp + BitVec.ofNat 64 i) =
        (initial.mem.writeBytes (frameBase initial) (Discv5.Bucket.ARM64.savedBytes initial 6)).read8
          (frameBase initial + BitVec.ofNat 64 i))
    (stackApart : ∀ i < 96, ¬ (Discv5.Imported.Secp256k1Verify.ARM64.stack
      (verifyEntry base target s)).Contains (s.sp + BitVec.ofNat 64 i))
    (outputApart : ∀ i < 96, ¬ (Discv5.Imported.Secp256k1Verify.ARM64.output
      (verifyEntry base target s)).Contains (s.sp + BitVec.ofNat 64 i)) :
    let e := verifyEntry base target s
    let answer := reference (entryInput e)
    ∃ out, ∃ events : List InstructionObservation, ∃ v,
      Steps (program base target) s out ∧
      LinkedExecution (Discv5.Imported.Secp256k1Verify.ARM64.images (target .verify)) e events v ∧
      events.length ≤ instructionBound ∧ Returned e v answer ∧
      (∀ event ∈ events, event.pc ≠ base + 0x47c) ∧
      out.pc = initial.readReg64 .lr ∧ out.sp = initial.sp ∧ out.status = .Running ∧
      out.mem = v.mem ∧ out.readReg64 .x0 = (if answer = .checked true then 0 else 4) ∧
      ∀ i < 6, out.readReg64 (Discv5.Bucket.ARM64.saveOrder i).1 =
          initial.readReg64 (Discv5.Bucket.ARM64.saveOrder i).1 ∧
        out.readReg64 (Discv5.Bucket.ARM64.saveOrder i).2 =
          initial.readReg64 (Discv5.Bucket.ARM64.saveOrder i).2 := by
  let e := verifyEntry base target s
  let answer := reference (entryInput e)
  have path : Steps (program base target) s e := verifyEntry_steps pc live loaded disp
  have eLR : e.readReg64 .lr = base + 0x47c := by simp [e, verifyEntry, Reg.lr]
  have eX20 : e.readReg64 .x20 = s.readReg64 .x20 := by
    simp (config := {decide := true}) [e, verifyEntry, Reg.lr, Reg.x0, Reg.x1, Reg.x2, Reg.x3, Reg.x20]
  have eX3 : e.readReg64 .x3 = s.readReg64 .x20 + 472#64 := by
    simp (config := {decide := true}) [e, verifyEntry, Reg.lr, Reg.x3]
  obtain ⟨events, v, verifies, linked, bound, result, first, verdictRead⟩ := invoked
  have vPC := result.continuation.trans eLR
  have vSP : v.sp = s.sp := result.stackRestored
  have vX20 : v.readReg64 .x20 = s.readReg64 .x20 := by
    exact (show v.readReg64 .x20 = e.readReg64 .x20 from result.abiSaved ⟨3, by decide⟩).trans eX20
  have vLoaded : (program base target).CodeLoaded v.mem := linked.keeps_code loaded
  have vValidRead : v.readReg64 .x0 = 0 → v.mem.canRead (v.readReg64 .x20 + 472#64) 8 = true := by
    intro returned
    rw [vX20, ← eX3]
    exact verdictRead returned
  have vRead : ∀ i, i + 8 ≤ 96 → v.mem.canRead (v.sp + BitVec.ofNat 64 i) 8 = true := by
    intro i fit
    rw [vSP]
    exact Discv5.MessageDecrypt.ARM64.LinkedExecution.keeps_read linked _ _ (read i fit)
  have vSaved : ∀ i < 96,
      v.mem.read8 (v.sp + BitVec.ofNat 64 i) =
        (initial.mem.writeBytes (frameBase initial) (Discv5.Bucket.ARM64.savedBytes initial 6)).read8
          (frameBase initial + BitVec.ofNat 64 i) := by
    intro i fit
    rw [vSP]
    simpa only [Memory.read8, result.frame _ (stackApart i fit) (Or.inr (outputApart i fit))] using saved i fit
  obtain ⟨out, tail, link, outSP, running, memory, status, regs⟩ := finishVerification
    vPC result.live vLoaded vValidRead (vSP.trans sp)
    (by simpa only [State.spAligned, vSP] using aligned) vRead vSaved
  have wordEq : ∀ valid, answer = .checked valid →
      v.mem.read64 (v.readReg64 .x20 + 472#64) = if valid then 1 else 0 := by
    intro valid checked
    rw [vX20, ← eX3]
    exact returnedWord result checked
  exact ⟨out, events, v, appendSteps path (appendSteps verifies tail), linked, bound, result,
    by simpa only [eLR] using first, link, outSP, running, memory,
    status.trans (verdictStatus answer _ _ result.status wordEq), regs⟩

end Discv5.ENRDecode.ARM64
