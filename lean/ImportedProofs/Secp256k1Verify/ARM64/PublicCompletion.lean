import ImportedProofs.Secp256k1Verify.ARM64.PublicPoints
import ImportedProofs.Secp256k1Verify.ARM64.PublicScalars

namespace Discv5.Imported.Secp256k1Verify.ARM64

open Arm64 (State)
open Crypto.ARM64.Imported
open Crypto.ARM64.Linked (LinkedExecution LinkedSchedule)
open Crypto.AES128CTR.ARM64 (PublicRegisters)
open Secp256k1LiftX (ProjectivePoint liftX)

set_option maxRecDepth 24000
set_option maxHeartbeats 12000000

private theorem WrapperPublic.location {s t x y : State} (same : WrapperPublic s t) {off : Word}
    (a : x.pc = s.pc + off) (b : y.pc = t.pc + off) : x.pc = y.pc :=
  a.trans ((congrArg (· + off) same.pc).trans b.symm)

private theorem WrapperPublic.stackLocation {s t x y : State} (same : WrapperPublic s t)
    (a : x.sp = s.sp - 928#64) (b : y.sp = t.sp - 928#64) : x.sp = y.sp :=
  a.trans ((congrArg (· - 928#64) same.sp).trans b.symm)

private theorem WrapperPublic.orderLocation {s t x y : State} (same : WrapperPublic s t)
    (a : x.readReg64 .x26 = s.pc + BitVec.ofNat 64 orderRecordOffset)
    (b : y.readReg64 .x26 = t.pc + BitVec.ofNat 64 orderRecordOffset) :
    x.readReg64 .x26 = y.readReg64 .x26 :=
  a.trans ((congrArg (· + BitVec.ofNat 64 orderRecordOffset) same.pc).trans b.symm)

theorem WrapperPublic.accepted_trace {s t u v : State} (same : WrapperPublic s t)
    (hs : Entry s) (ht : Entry t) {p : ProjectivePoint} {a b : List InstructionObservation}
    (left : AcceptedRun s u p a) (right : AcceptedRun t v p b) (returned : u.pc = v.pc) : a = b := by
  obtain ⟨a0, a1, a2, a3, a4, a5, a6, aA, aB, aC, aD, aE, aF, aG, aH,
    sigA, sigTraceA, hashA, hashTraceA, setupA, setupTraceA, setupEndA,
    scalarA, scalarTraceA, mulA, mulTraceA, sumA, sumTraceA, normalA, normalTraceA, endTraceA, rfl⟩ := left
  obtain ⟨b0, b1, b2, b3, b4, b5, b6, bA, bB, bC, bD, bE, bF, bG, bH,
    sigB, sigTraceB, hashB, hashTraceB, setupB, setupTraceB, setupEndB,
    scalarB, scalarTraceB, mulB, mulTraceB, sumB, sumTraceB, normalB, normalTraceB, endTraceB, rfl⟩ := right
  have sig := same.accept_signature_trace hs ht sigTraceA sigTraceB sigA.live sigB.live
  have hash := prepare_hash_trace (same.location sigA.pc sigB.pc) (same.stackLocation sigA.stack sigB.stack)
    (sigA.pointers.hash.trans (same.hashPointer.trans sigB.pointers.hash.symm))
    (same.orderLocation sigA.pointers.order sigB.pointers.order) hashTraceA hashTraceB hashA.live hashB.live
  have setupPublic : PublicRegisters [26#5] a1 b1 := by
    refine ⟨same.location hashA.pc hashB.pc, same.stackLocation hashA.stack hashB.stack, ?_⟩
    intro r h
    obtain rfl := List.mem_singleton.mp h
    exact same.orderLocation hashA.orderRecord hashB.orderRecord
  have setup := setupTraceA.trans ((setup_trace setupPublic (setupEndA ▸ setupA.state.live)
    (setupEndB ▸ setupB.state.live)).trans setupTraceB.symm)
  have scalar := scalarTraceA.public_trace same.pc same.sp scalarTraceB
  have pcB : b3.pc = s.pc + 0x258#64 := by rw [same.pc]; exact scalarB.pc
  have pcBsum : b4.pc = s.pc + 0x278#64 := by rw [same.pc]; exact mulB.pc
  have pcBnorm : b5.pc = s.pc + 0x288#64 := by rw [same.pc]; exact sumB.pc
  rw [← same.pc] at mulTraceB sumTraceB
  have mul := mulTraceA.public_trace scalarA.pc pcB (same.stackLocation scalarA.stack scalarB.stack)
    scalarA.live scalarB.live mulTraceB
  have sum := sumTraceA.public_trace mulA.pc pcBsum (same.stackLocation mulA.stack mulB.stack)
    mulA.live mulB.live sumTraceB
  have normal := normalTraceA.public_trace sumA.pc pcBnorm (same.stackLocation sumA.stack sumB.stack)
    sumA.live sumB.live normalTraceB
  have tail := VerdictTrace.public_trace same (same.location normalA.pc normalB.pc)
    (same.stackLocation normalA.stack normalB.stack)
    (same.orderLocation normalA.orderRecord normalB.orderRecord) endTraceA endTraceB returned
  rw [sig, hash, setup, scalar, mul, sum, normal, tail]

theorem WrapperPublic.scheduled_valid_signature_trace {s t : State} (same : WrapperPublic s t)
    (hs : Entry s) (ht : Entry t) (cs : CurveConstants s) (ct : CurveConstants t) {point : ProjectivePoint}
    (key : liftX (inputTag s) (inputX s) = some point) (valid : signatureAllowed (inputR s) (inputS s) = true)
    {ea : BorrowEnvironment (scope s) (fun _ => True)} {eb : BorrowEnvironment (scope t) (fun _ => True)}
    {i j : Nat} {u v : State} {a b : List InstructionObservation}
    (left : LinkedSchedule (images s.pc) ea i s a u) (right : LinkedSchedule (images t.pc) eb j t b v)
    (retU : u.pc = s.readReg64 .lr) (retV : v.pc = t.readReg64 .lr) : a = b := by
  have keyT : liftX (inputTag t) (inputX t) = some point := by
    rwa [← same.tag, ← same.coordinate]
  have validT : signatureAllowed (inputR t) (inputS t) = true := by
    rwa [← same.r, ← same.sValue]
  obtain ⟨traceA, _, ra, _, fa, ta⟩ := hs.admitView.validSignatureReturn cs.view key valid
  obtain ⟨traceB, _, rb, _, fb, tb⟩ := ht.admitView.validSignatureReturn ct.view keyT validT
  have trace := same.scoped.accepted_trace hs.admitView ht.admitView ta tb
    (fa.continuation.trans (same.link.trans fb.continuation.symm))
  obtain ⟨_, scheduleA, aEnd⟩ := scheduleOnView hs ra ea i fa.continuation
  obtain ⟨_, scheduleB, bEnd⟩ := scheduleOnView ht rb eb j fb.continuation
  have la := (first_return_unique left scheduleA retU aEnd hs.continuationUnfetched).1
  have lb := (first_return_unique right scheduleB retV bEnd ht.continuationUnfetched).1
  exact la.trans (trace.trans lb.symm)

theorem WrapperPublic.scheduled_trace {s t : State} (same : WrapperPublic s t) (hs : Entry s) (ht : Entry t)
    (cs : CurveConstants s) (ct : CurveConstants t)
    {ea : BorrowEnvironment (scope s) (fun _ => True)} {eb : BorrowEnvironment (scope t) (fun _ => True)}
    {i j : Nat} {u v : State} {a b : List InstructionObservation}
    (left : LinkedSchedule (images s.pc) ea i s a u) (right : LinkedSchedule (images t.pc) eb j t b v)
    (retU : u.pc = s.readReg64 .lr) (retV : v.pc = t.readReg64 .lr) : a = b := by
  cases key : liftX (inputTag s) (inputX s) with
  | none => exact same.scheduled_reject_trace hs ht key left right retU retV
  | some p =>
    cases valid : signatureAllowed (inputR s) (inputS s) with
    | false => exact same.scheduled_failed_signature_trace hs ht key valid left right retU retV
    | true => exact same.scheduled_valid_signature_trace hs ht cs ct key valid left right retU retV

end Discv5.Imported.Secp256k1Verify.ARM64
