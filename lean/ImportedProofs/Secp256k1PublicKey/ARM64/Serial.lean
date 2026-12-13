import ImportedProofs.Secp256k1PublicKey.ARM64.Prepare
import ImportedProofs.Secp256k1PublicKey.ARM64.Rejection
import ImportedProofs.Secp256k1PublicKey.ARM64.SuccessEndTrace
import ImportedProofs.Secp256k1PublicKey.ARM64.ChildrenTrace

namespace Discv5.Imported.Secp256k1PublicKey.ARM64

open Arm64 (State)
open Crypto.ARM64.Imported (runDecoded InstructionObservation)
open Crypto.HMACSHA256.ARM64 (decodedEvents decodedEvents_length)
open Crypto.ARM64.Linked (LinkedExecution)
open Crypto.ChaCha20.ARM64 (execute)
open Crypto.Kzg.FrFromDigest (digestWords)
open Secp256k1PointMul.ARM64 (Invocation SerialEffect inputPoint scalarAt view scopeAt)
open Secp256k1PointAffine.ARM64 (WrapperEntry)

def scalarOf (s : State) : Nat := (digestWords s.mem (s.readReg64 .x0)).value

structure SuccessStages (base : BitVec 64) (initial : State) where
  prepare : ∀ decision, Dispatched base initial decision → PrepareMemory decision
  children : ∀ decision, Dispatched base initial decision →
    let site := runDecoded prepareMul decision
    (program base).CodeLoaded site.mem ∧
      ∃ inv : Invocation (mulBase base),
        inv.cpu = mulEntryView base site ∧ scalarAt inv.cpu = scalarOf initial ∧
        inputPoint inv = generator ∧
        (∀ events small out, SerialEffect inv events small →
          small = view (scopeAt (mulBase base) (execute mulBranch site)) out →
          MulFrame base site out → out.pc = base + 0xe0#64 → out.sp = site.sp →
          out.status = .Running → WrapperEntry (enterAffine out))
  publish : ∀ decision, Dispatched base initial decision →
    let site := runDecoded prepareMul decision
    ∀ next events, ChildTrace base site events next → ChildResult base site next (scalarOf initial) →
      site.sp = initial.sp - 384#64 → site.readReg64 .x20 = initial.readReg64 .x1 →
      SuccessReturnAdmission base initial next

set_option maxRecDepth 24000 in
set_option maxHeartbeats 12000000 in
structure SuccessWitness (base : BitVec 64) (initial : State) (events : List InstructionObservation) where
  decision : State
  checked : Dispatched base initial decision
  decisionLoaded : (program base).CodeLoaded decision.mem
  site : State
  siteExact : site = runDecoded prepareMul decision
  prep : Prepared decision site
  childrenEvents : List InstructionObservation
  terminal : State
  childTrace : ChildTrace base site childrenEvents terminal
  terminalFacts : ChildResult base site terminal (scalarOf initial)
  finishing : SuccessReturnAdmission base initial terminal
  shape : events = ((dispatchEvents initial ++ decodedEvents prepareMul decision) ++ childrenEvents) ++
    successfulExitEvents terminal

set_option maxRecDepth 24000 in
set_option maxHeartbeats 10000000 in
theorem successful_serial_traced {base : BitVec 64} (s : State) (entry : DispatchMemory base s)
    (start : s.pc = base) (active : s.status = .Running)
    (image : (program base).CodeLoaded s.mem) (valid : validScalar (scalarOf s))
    (stages : SuccessStages base s) :
    ∃ events t, LinkedExecution (images base) s events t ∧ ReturnedSuccess s t (scalarOf s) ∧
      Nonempty (SuccessWitness base s events) ∧
      events.length ≤ Secp256k1PointMul.ARM64.instructionCount + 116752 := by
  obtain ⟨decision, dispatch, dispatchCount, checked, _⟩ := dispatch_replay_trace s entry start active image
  let site := runDecoded prepareMul decision
  have decisionPC : decision.pc = base + 0x74#64 := by
    unfold scalarOf at valid
    rw [checked.pc, if_pos valid]
  have aligned : decision.spAligned = true := by
    change (decision.sp &&& 15#64 == 0#64) = true
    rw [checked.stack, entry.localAligned]
    rfl
  have prepared := prepare_effect decision aligned (stages.prepare decision checked)
  have decisionLoaded : (program base).CodeLoaded decision.mem := checked.memory.symm ▸ entry.codeKept
  have prepareRun := wrapper_fragment argument_code.1 decisionPC decisionLoaded (prepared.live.trans checked.live)
  obtain ⟨siteLoaded, inv, cpu, key, gen, admitAffine⟩ := stages.children decision checked
  have sitePC : site.pc = base + BitVec.ofNat 64 mulCall := by
    rw [show site.pc = _ from prepared.pc, decisionPC]
    simp [mulCall, BitVec.add_assoc]
  obtain ⟨children, next, childRun, done, ⟨childTrace⟩⟩ := child_calls_traced sitePC (prepared.live.trans checked.live)
    siteLoaded (by rw [prepared.dst, prepared.stack]) inv cpu key valid gen admitAffine
  have stack : site.sp = s.sp - 384#64 := prepared.stack.trans checked.stack
  have dst : site.readReg64 .x20 = s.readReg64 .x1 := prepared.output.trans checked.output
  have last := stages.publish decision checked next children childTrace done stack dst
  obtain ⟨closing, t, exitRun, closingCount, returned, exitShape⟩ := success_return_traced done stack dst last
  let events := ((dispatchEvents s ++ decodedEvents prepareMul decision) ++ children) ++ closing
  refine ⟨events, t, (((dispatch.append prepareRun).append childRun).append exitRun), returned, ?_, ?_⟩
  · refine ⟨⟨decision, checked, decisionLoaded, site, rfl, prepared, children, next, childTrace,
      done, last, ?_⟩⟩
    change ((dispatchEvents s ++ decodedEvents prepareMul decision) ++ children) ++ closing = _
    rw [exitShape]
    rfl
  · have childBound := childTrace.bound
    have prepCount : prepareMul.length = 26 := by decide +kernel
    simp only [events, List.length_append, dispatchCount, decodedEvents_length, prepCount, closingCount]
    omega

theorem successful_serial {base : BitVec 64} (s : State) (entry : DispatchMemory base s)
    (start : s.pc = base) (active : s.status = .Running)
    (image : (program base).CodeLoaded s.mem) (valid : validScalar (scalarOf s))
    (stages : SuccessStages base s) :
    ∃ events t, LinkedExecution (images base) s events t ∧ ReturnedSuccess s t (scalarOf s) := by
  obtain ⟨events, t, run, returned, _, _⟩ := successful_serial_traced s entry start active image valid stages
  exact ⟨events, t, run, returned⟩

end Discv5.Imported.Secp256k1PublicKey.ARM64
