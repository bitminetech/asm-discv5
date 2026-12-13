import Proofs.Discv5IDVerifyARM64Payload
import Proofs.Discv5IDVerifyARM64PublicLocal
import Proofs.Discv5IDVerifyARM64DigestRun

namespace Discv5.IDVerify.ARM64

open Arm64 Crypto.ARM64.Imported
open Crypto.HMACSHA256.ARM64 (decodedEvents)
open Discv5.Copy.ARM64 (Completed Observation PublicEq)

structure PublicGeometry (s t : State) : Prop where
  pc : s.pc = t.pc
  stack : s.sp = t.sp
  link : s.readReg64 .lr = t.readReg64 .lr
  key : s.readReg64 .x0 = t.readReg64 .x0
  challenge : s.readReg64 .x1 = t.readReg64 .x1
  header : s.readReg64 .x2 = t.readReg64 .x2
  destination : s.readReg64 .x3 = t.readReg64 .x3
  output : s.readReg64 .x4 = t.readReg64 .x4

structure PublicInput (s t : State) : Prop where
  geometry : PublicGeometry s t
  keyBytes : (inputs s).publicKey = (inputs t).publicKey
  challengeBytes : (inputs s).challenge = (inputs t).challenge
  ephemeralBytes : (inputs s).ephemeralKey = (inputs t).ephemeralKey
  destinationBytes : (inputs s).destination = (inputs t).destination
  signatureBytes : (inputs s).signature = (inputs t).signature

theorem PublicInput.digest {s t : State} (same : PublicInput s t) :
    (inputs s).digest = (inputs t).digest := by
  rw [Input.digest, Input.digest, same.challengeBytes, same.ephemeralBytes, same.destinationBytes]

theorem PublicInput.result {s t : State} (same : PublicInput s t) :
    reference (inputs s) = reference (inputs t) := by
  simp only [reference, Input.decodedKey, Input.lowS, same.keyBytes, same.signatureBytes,
    same.challengeBytes, same.ephemeralBytes, same.destinationBytes]

private theorem PublicGeometry.domain {layout : LinkLayout} {s t : State}
    (same : PublicGeometry s t) (entryA : CallerEntry layout s) (entryB : CallerEntry layout t) :
    PublicEq (domainCall layout s) (domainCall layout t) := by
  obtain ⟨pcA, spA, lrA, destA, srcA, countA, _, _⟩ := entryA.domainRegisters
  obtain ⟨pcB, spB, lrB, destB, srcB, countB, _, _⟩ := entryB.domainRegisters
  exact ⟨pcA.trans ((congrArg copyAddress same.pc).trans pcB.symm),
    destA.trans ((congrArg (· - 288#64) same.stack).trans destB.symm),
    srcA.trans ((congrArg domainAddress same.pc).trans srcB.symm), countA.trans countB.symm,
    spA.trans ((congrArg (· - 288#64) same.stack).trans spB.symm),
    lrA.trans ((congrArg (· + 0x48#64) same.pc).trans lrB.symm)⟩

private theorem domain_public {layout : LinkLayout} {s t a b : State} {ta tb : List Observation}
    (entryA : CallerEntry layout s) (entryB : CallerEntry layout t)
    (same : PublicGeometry s t)
    (doneA : Completed (domainCall layout s) a ta) (doneB : Completed (domainCall layout t) b tb) :
    domainTrace layout s ta = domainTrace layout t tb := by
  have equal := (_root_.ARM64.discv5_copy.equal.publicTrace _ _ _ _ _ _
    entryA.domainEntry entryB.domainEntry (same.domain entryA entryB) doneA doneB).1
  have left := open_frame s entryA.saveAccess
  have right := open_frame t entryB.saveAccess
  have pc := left.pc.trans ((congrArg (· + 0x44#64) same.pc).trans right.pc.symm)
  have sp := left.stack.trans ((congrArg (· - 288#64) same.stack).trans right.stack.symm)
  unfold domainTrace
  rw [entry_public entryA entryB same.pc same.stack, equal]
  change _ ++ [instructionObservation (.bl _) _] ++ _ = _ ++ [instructionObservation (.bl _) _] ++ _
  rw [branch_link_public pc sp, same.stack, same.pc]

private theorem source_public (site : PayloadSite) {s t : State} (same : PublicGeometry s t) :
    (site.source s).base = (site.source t).base := by
  cases site with
  | challenge => exact same.challenge
  | ephemeral => exact congrArg (· + 160#64) same.header
  | destination => exact same.destination

private theorem payload_public (site : PayloadSite) {layout : LinkLayout} {s t a b c d : State}
    {ta tb : List Observation} (same : PublicGeometry s t)
    (beforeA : Body s a) (beforeB : Body t b)
    (atA : a.pc = s.pc + BitVec.ofNat 64 site.offset) (atB : b.pc = t.pc + BitVec.ofNat 64 site.offset)
    (cursorA : a.readReg64 .x0 = s.sp - 288#64 + BitVec.ofNat 64 site.position)
    (cursorB : b.readReg64 .x0 = t.sp - 288#64 + BitVec.ofNat 64 site.position)
    (entryA : Discv5.Copy.ARM64.Entry (site.child layout s a))
    (entryB : Discv5.Copy.ARM64.Entry (site.child layout t b))
    (doneA : Completed (site.child layout s a) c ta) (doneB : Completed (site.child layout t b) d tb) :
    site.physical layout s a ta = site.physical layout t b tb := by
  obtain ⟨readyA, pcA, lrA, destA, srcA, countA⟩ := site.registers layout beforeA atA
  obtain ⟨readyB, pcB, lrB, destB, srcB, countB⟩ := site.registers layout beforeB atB
  have sp := beforeA.sp.trans ((congrArg (· - 288#64) same.stack).trans beforeB.sp.symm)
  have current := atA.trans ((congrArg (· + BitVec.ofNat 64 site.offset) same.pc).trans atB.symm)
  have dst := destA.trans (cursorA.trans
    ((congrArg (fun sp => sp - 288#64 + BitVec.ofNat 64 site.position) same.stack).trans
      (cursorB.symm.trans destB.symm)))
  have relation : PublicEq (site.child layout s a) (site.child layout t b) :=
    ⟨pcA.trans ((congrArg copyAddress same.pc).trans pcB.symm), dst,
      srcA.trans ((source_public site same).trans srcB.symm), countA.trans countB.symm, sp,
      lrA.trans ((congrArg (· + BitVec.ofNat 64 site.resume) same.pc).trans lrB.symm)⟩
  have equal := (_root_.ARM64.discv5_copy.equal.publicTrace _ _ _ _ _ _ entryA entryB relation doneA doneB).1
  have decoded : decodedEvents site.setup a = decodedEvents site.setup b := by
    cases site <;> exact small_public current sp _ _
  have branchPC := readyA.trans ((congrArg (· + BitVec.ofNat 64 site.call.offset) same.pc).trans readyB.symm)
  unfold PayloadSite.physical
  rw [decoded, equal]
  change _ ++ [instructionObservation (.bl _) _] ++ _ = _ ++ [instructionObservation (.bl _) _] ++ _
  rw [branch_link_public branchPC sp, same.stack, same.pc]

theorem PayloadExecution.public {layout : LinkLayout} {s t a b c d a' b' c' d' : State}
    {ta tb tc td ta' tb' tc' td' : List Observation}
    (entryA : CallerEntry layout s) (entryB : CallerEntry layout t)
    (same : PublicGeometry s t)
    (left : PayloadExecution layout s a b c d ta tb tc td)
    (right : PayloadExecution layout t a' b' c' d' ta' tb' tc' td') :
    domainTrace layout s ta ++ PayloadSite.challenge.physical layout s a tb ++
      PayloadSite.ephemeral.physical layout s b tc ++ PayloadSite.destination.physical layout s c td =
    domainTrace layout t ta' ++ PayloadSite.challenge.physical layout t a' tb' ++
      PayloadSite.ephemeral.physical layout t b' tc' ++ PayloadSite.destination.physical layout t c' td' := by
  rw [domain_public entryA entryB same left.domain right.domain,
    payload_public .challenge same left.bodyA right.bodyA left.domainResume right.domainResume
      left.cursorA right.cursorA left.challengeEntry right.challengeEntry left.challenge right.challenge,
    payload_public .ephemeral same left.bodyB right.bodyB left.challengeResume right.challengeResume
      left.cursorB right.cursorB left.ephemeralEntry right.ephemeralEntry left.ephemeral right.ephemeral,
    payload_public .destination same left.bodyC right.bodyC left.ephemeralResume right.ephemeralResume
      left.cursorC right.cursorC left.destinationEntry right.destinationEntry left.destination right.destination]

end Discv5.IDVerify.ARM64
