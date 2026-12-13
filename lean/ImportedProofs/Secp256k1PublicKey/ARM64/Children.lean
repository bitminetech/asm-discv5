import ImportedProofs.Secp256k1PublicKey.ARM64.Arguments
import ImportedProofs.Secp256k1PublicKey.ARM64.SuccessMath
import ImportedProofs.Secp256k1PointMul.ARM64.Shared
import ImportedProofs.Secp256k1PublicKey.ARM64.AffineCall
import ImportedProofs.Secp256k1PublicKey.ARM64.LinkedFrame
import ImportedProofs.Secp256k1PointAffine.ARM64.WrapperEntry

namespace Discv5.Imported.Secp256k1PublicKey.ARM64

open Arm64 (State)
open Secp256k1PointMul.ARM64 (view scopeAt view_pc view_reg view_sp view_live point_view restore_linked_path)
open Crypto.ARM64.Imported (InstructionObservation instructionObservation runDecoded)
open Crypto.ARM64.Linked (LinkedExecution)
open Crypto.ChaCha20.ARM64 (execute)
open Crypto.P256.ModAdd.ARM64 (readLimbs)
open Secp256k1PointMul.ARM64 (Invocation SerialEffect execute_serial destination scalarAt inputPoint)
open Secp256k1PointAffine.ARM64 (WrapperEntry FunctionalStages whole_replay exit exitEntry trace outputAffine inputAffine)

def affineSite (s : State) : State := runDecoded prepareAffine s
def enterAffine (s : State) : State := execute affineBranch (affineSite s)

private theorem mul_registers (s : State) :
    (execute mulBranch s).readReg64 .x0 = s.readReg64 .x0 ∧
    (execute mulBranch s).readReg64 .x20 = s.readReg64 .x20 := by
  simp [mulBranch, execute, Arm64.execInstWithSvc, Arm64.State.readReg64, Arm64.State.writeReg64,
    Arm64.State.setPC, Arm64.RegFile.read, Arm64.RegFile.write]

private theorem affine_registers (s : State) :
    (execute affineBranch s).readReg64 .x0 = s.readReg64 .x0 ∧
    (execute affineBranch s).readReg64 .x1 = s.readReg64 .x1 ∧
    (execute affineBranch s).readReg64 .x20 = s.readReg64 .x20 := by
  simp [affineBranch, execute, Arm64.execInstWithSvc, Arm64.State.readReg64, Arm64.State.writeReg64,
    Arm64.State.setPC, Arm64.RegFile.read, Arm64.RegFile.write]

noncomputable def mulEntryView (base : BitVec 64) (s : State) : State :=
  view (scopeAt (mulBase base) (execute mulBranch s)) (execute mulBranch s)

structure MulFrame (base : BitVec 64) (site out : State) : Prop where
  outside : ∀ p, ¬ (scopeAt (mulBase base) (execute mulBranch site)).exclusive p →
    out.mem.cells p = (execute mulBranch site).mem.cells p
  read : ∀ p bytes, (execute mulBranch site).mem.canRead p bytes = true → out.mem.canRead p bytes = true
  write : ∀ p bytes, out.mem.canWrite p bytes = (execute mulBranch site).mem.canWrite p bytes
  code : ∀ image : Arm64.Program, image.CodeLoaded (execute mulBranch site).mem → image.CodeLoaded out.mem

structure ChildResult (base : BitVec 64) (s t : State) (d : Nat) : Prop where
  pc : t.pc = base + 0xec#64
  sp : t.sp = s.sp
  destination : t.readReg64 .x20 = s.readReg64 .x20
  live : t.status = .Running
  point : Matches d (.valid (encodeCoordinates (readLimbs t.mem (t.sp + 224#64)).value
    (readLimbs t.mem (t.sp + 256#64)).value))

set_option maxRecDepth 24000 in
set_option maxHeartbeats 12000000 in
structure ChildTrace (base : BitVec 64) (s : State) (events : List InstructionObservation) (t : State) where
  invocation : Invocation (mulBase base)
  entry : invocation.cpu = mulEntryView base s
  mulEvents : List InstructionObservation
  mulOut : State
  mulRestricted : State
  product : SerialEffect invocation mulEvents mulRestricted
  mulLive : mulOut.status = .Running
  mulPC : mulOut.pc = base + 0xe0#64
  mulSP : mulOut.sp = s.sp
  mulOutput : mulOut.readReg64 .x20 = s.readReg64 .x20
  argsLoaded : (program base).CodeLoaded mulOut.mem
  mulFrame : MulFrame base s mulOut
  entryAffine : WrapperEntry (affineEntryView (enterAffine mulOut))
  affineStages : FunctionalStages entryAffine
  terminalCode : ∀ image : Arm64.Program, image.CodeLoaded mulOut.mem → image.CodeLoaded t.mem
  terminalRead : ∀ p bytes, mulOut.mem.canRead p bytes = true → t.mem.canRead p bytes = true
  terminalWrite : ∀ p bytes, t.mem.canWrite p bytes = mulOut.mem.canWrite p bytes
  terminalFrame : ∀ p, ¬ (affineScope (enterAffine mulOut)).exclusive p → t.mem.cells p = mulOut.mem.cells p
  shape : events =
    ((([instructionObservation mulBranch s] ++ mulEvents) ++
      Crypto.HMACSHA256.ARM64.decodedEvents prepareAffine mulOut) ++
      [instructionObservation affineBranch (affineSite mulOut)]) ++
      trace entryAffine.prefix affineStages.first.out

set_option maxRecDepth 22000 in
set_option maxHeartbeats 12000000 in
theorem child_calls_traced {base : BitVec 64} {s : State}
    (pc : s.pc = base + BitVec.ofNat 64 mulCall)
    (live : s.status = .Running) (loaded : (program base).CodeLoaded s.mem)
    (addr : s.readReg64 .x0 = s.sp + 128#64)
    (mul : Invocation (mulBase base)) (mulCPU : mul.cpu = mulEntryView base s)
    (key : scalarAt mul.cpu = d) (valid : validScalar d) (gen : inputPoint mul = generator)
    (affineAdmission : ∀ events small out, SerialEffect mul events small →
      small = view (scopeAt (mulBase base) (execute mulBranch s)) out →
      MulFrame base s out → out.pc = base + 0xe0#64 → out.sp = s.sp →
      out.status = .Running → WrapperEntry (enterAffine out)) :
    ∃ events t, LinkedExecution (images base) s events t ∧ ChildResult base s t d ∧
      Nonempty (ChildTrace base s events t) := by
  have callEffect := mul_branch base s pc
  have callLive : (execute mulBranch s).status = .Running := by
    simpa only [mulCPU, mulEntryView, view_live] using mul.live
  have callRun := wrapper_one pc (by decide) call_decoding.1 loaded (.call _) live callLive
  obtain ⟨mulEvents, restricted, mulDone⟩ := execute_serial mul
  obtain ⟨mulOut, mulRun, seen, outside⟩ := restore_linked_path mulDone.run (execute mulBranch s) mulCPU
  have frame : MulFrame base s mulOut :=
    ⟨outside, linked_read mulRun, linked_write mulRun, fun _ h => mulRun.keeps_code h⟩
  have kept : (program base).CodeLoaded mulOut.mem :=
    frame.code _ (callEffect.2.2.1.symm ▸ loaded)
  have mulPC : mulOut.pc = base + 0xe0#64 := by
    simpa only [seen, mulCPU, mulEntryView, view_pc, view_reg, callEffect.2.1] using mulDone.returned.pc
  have mulSP : mulOut.sp = s.sp := by
    simpa only [seen, mulCPU, mulEntryView, view_sp, callEffect.2.2.2] using mulDone.returned.sp
  have mulLive : mulOut.status = .Running := by
    simpa only [seen, view_live] using mulDone.returned.live
  have mulOutput : mulOut.readReg64 .x20 = s.readReg64 .x20 := by
    have saved : restricted.readReg64 .x20 = mul.cpu.readReg64 .x20 :=
      mulDone.returned.registers ⟨3, by decide⟩
    simpa only [seen, mulCPU, mulEntryView, view_reg, (mul_registers s).2] using saved
  have productPoint : Secp256k1PointMul.ARM64.outputPoint mul restricted =
      Secp256k1PointMul.ARM64.outputPoint mul mulOut := by
    simp only [Secp256k1PointMul.ARM64.outputPoint, seen, point_view]
  let site := affineSite mulOut
  let a := enterAffine mulOut
  have prepared := affine_arguments mulOut
  have sitePC : site.pc = base + BitVec.ofNat 64 affineCall := by
    rw [show site.pc = _ from prepared.pc, mulPC]
    simp [affineCall, BitVec.add_assoc]
  have siteLive : site.status = .Running := prepared.live.trans mulLive
  have siteMem : site.mem = mulOut.mem := prepared.memory
  have codeAtSite : (program base).CodeLoaded site.mem := by
    rw [siteMem]
    exact kept
  have args := wrapper_fragment argument_code.2 mulPC (kept) siteLive
  have affineEffect := affine_branch base site sitePC
  have affineLive : a.status = .Running := siteLive
  have affineCallRun := wrapper_one sitePC (by decide) call_decoding.2 codeAtSite (.call _) siteLive affineLive
  have aPC : a.pc = affineBase base := affineEffect.1
  have aSP : a.sp = s.sp := affineEffect.2.2.2.trans (prepared.stack.trans mulSP)
  have aInput : a.readReg64 .x1 = (destination mul.cpu).base := by
    rw [show a.readReg64 .x1 = site.readReg64 .x1 from (affine_registers site).2.1,
      show site.readReg64 .x1 = _ from prepared.point, mulSP, mulCPU, mulEntryView]
    change s.sp + 128#64 = (execute mulBranch s).readReg64 .x0
    rw [(mul_registers s).1, addr]
  have aOutput : a.readReg64 .x0 = s.sp + 224#64 := by
    rw [show a.readReg64 .x0 = site.readReg64 .x0 from (affine_registers site).1,
      show site.readReg64 .x0 = _ from prepared.dst, mulSP]
  have aSaved : a.readReg64 .x20 = s.readReg64 .x20 :=
    (affine_registers site).2.2.trans (prepared.output.trans mulOutput)
  have aMem : a.mem = mulOut.mem := affineEffect.2.2.1.trans siteMem
  have admission := affine_admission_view (affineAdmission mulEvents restricted mulOut mulDone seen frame mulPC mulSP mulLive)
  obtain ⟨stage⟩ := admission.functionalStages
  obtain ⟨t, affineDone⟩ := affine_replay admission stage
  have affineRun := affineDone.run
  rw [aPC] at affineRun
  have returned := affineDone.returned
  have sp : t.sp = s.sp := returned.stack.trans aSP
  have encoding := child_arithmetic key valid gen mulDone.output.valid mulDone.output.value
    aInput aMem productPoint affineDone.output
  have output : outputAffine a t = ((readLimbs t.mem (t.sp + 224#64)).value,
      (readLimbs t.mem (t.sp + 256#64)).value) := by
    unfold outputAffine
    rw [aOutput, sp]
    simp [BitVec.add_assoc]
  rw [output] at encoding
  refine ⟨_, t, ((((callRun.append (embed_mul mulRun)).append args).append affineCallRun).append (embed_affine affineRun)), ?_, ?_⟩
  · exact ⟨returned.pc.trans affineEffect.2.1, sp,
      (returned.preserved ⟨3, by decide⟩).trans aSaved, returned.live, encoding⟩
  · exact ⟨⟨mul, mulCPU, mulEvents, mulOut, restricted, mulDone, mulLive, mulPC, mulSP, mulOutput,
      kept, frame, admission, stage,
      (fun image h => affineRun.keeps_code (aMem.symm ▸ h)),
      (fun p n grant => linked_read affineRun p n (aMem.symm ▸ grant)),
      (fun p n => (linked_write affineRun p n).trans (congrArg (·.canWrite p n) aMem)),
      fun p away => (affineDone.frame p away).trans (congrArg (·.cells p) aMem), rfl⟩⟩

theorem child_calls {base : BitVec 64} {s : State}
    (pc : s.pc = base + BitVec.ofNat 64 mulCall)
    (live : s.status = .Running) (loaded : (program base).CodeLoaded s.mem)
    (addr : s.readReg64 .x0 = s.sp + 128#64)
    (mul : Invocation (mulBase base)) (mulCPU : mul.cpu = mulEntryView base s)
    (key : scalarAt mul.cpu = d) (valid : validScalar d) (gen : inputPoint mul = generator)
    (affineAdmission : ∀ events small out, SerialEffect mul events small →
      small = view (scopeAt (mulBase base) (execute mulBranch s)) out →
      MulFrame base s out → out.pc = base + 0xe0#64 → out.sp = s.sp →
      out.status = .Running → WrapperEntry (enterAffine out)) :
    ∃ events t, LinkedExecution (images base) s events t ∧ ChildResult base s t d := by
  obtain ⟨events, t, run, returned, _⟩ := child_calls_traced pc live loaded addr mul mulCPU key valid gen
    affineAdmission
  exact ⟨events, t, run, returned⟩

end Discv5.Imported.Secp256k1PublicKey.ARM64
