import Proofs.Discv5IDVerifyRISCV64PublicCopies
import Proofs.Discv5IDVerifyRISCV64PublicHash

namespace Discv5.IDVerify.RISCV64

open LeanRV64D
open Crypto.RISCV64 Crypto.RISCV64.SailPort
open Discv5.Reseed.RISCV64 (TranslatedMemory PeerWrite nativeObservation)
open Discv5.Hash.RISCV64 (message_size)
open Discv5.Imported

private theorem body_clock {linked : LinkLayout} {a b : CPU} {tickA tickB : Nat}
    (countA : a.reg 11 = 155) (countB : b.reg 11 = 155) :
    verifyBodyTick linked a tickA - tickA = verifyBodyTick linked b tickB - tickB := by
  unfold verifyBodyTick verifyArgumentsTick hashBodyTick digestArgumentsTick hashSHASteps hashSetupSteps
  rw [message_size, message_size, countA, countB]
  omega

set_option maxRecDepth 80000 in
set_option maxHeartbeats 10000000 in
theorem ObservedInvocation.public_reports {layoutA layoutB : TranslatedMemory} {ordinaryA ordinaryB : Addr → Prop}
    {linked : LinkLayout} {envA : Nat → Option (PeerWrite layoutA ordinaryA)}
    {envB : Nat → Option (PeerWrite layoutB ordinaryB)} {tickA tickB : Nat}
    {enteredA finalA enteredB finalB : RegisterMachine} {s t logicalA logicalB : CPU}
    (left : ObservedInvocation layoutA ordinaryA linked envA tickA enteredA finalA s logicalA)
    (right : ObservedInvocation layoutB ordinaryB linked envB tickB enteredB finalB t logicalB)
    (same : PublicInput s t) :
    ∃ trace steps, ReportedInvocation left trace steps ∧ ReportedInvocation right trace steps := by
  obtain ⟨_, _, beforeReportA⟩ := left.reports
  obtain ⟨_, _, beforeReportB⟩ := right.reports
  obtain ⟨endA, nativeA, hashEndA, domA, chalA, ephA, beforeA, hashedA, returnedA,
    copyA, fourthA, hashA, verifyA, firstA, lastA, digestA, _, _, copiedA,
    earlierA, finalCopyA, digestReportA, _, logicalEqA, _, _⟩ := beforeReportA.traceStages
  obtain ⟨endB, nativeB, hashEndB, domB, chalB, ephB, beforeB, hashedB, returnedB,
    copyB, fourthB, hashB, verifyB, firstB, lastB, digestB, _, _, copiedB,
    earlierB, finalCopyB, digestReportB, _, logicalEqB, _, _⟩ := beforeReportB.traceStages
  obtain ⟨_, _, seqA, pc1A, pc2A, pc3A, earlierEqA, copyEqA⟩ := earlierA.split finalCopyA
  obtain ⟨_, _, seqB, pc1B, pc2B, pc3B, earlierEqB, copyEqB⟩ := earlierB.split finalCopyB
  obtain ⟨trace1, trace2, trace3, trace4⟩ :=
    same.copies seqA seqB (pc1A.trans pc1B.symm) (pc2A.trans pc2B.symm) (pc3A.trans pc3B.symm)
  have prefixEqual : firstA = firstB := by
    rw [earlierEqA, earlierEqB, entry_observations linked s t same.pc same.stack, trace1, trace2, trace3]
  have lastEqual : lastA = lastB := by rw [copyEqA, copyEqB, trace4]
  have hashPair := same.hash (linked := linked) seqA seqB fourthA.pc fourthB.pc layoutA layoutB
  have hashArgsA := hash_arguments_from_copies seqA linked
  have hashArgsB := hash_arguments_from_copies seqB linked
  have digestEqual := digestReportA.public digestReportB (fourthA.pc.trans fourthB.pc.symm) hashPair hashArgsA.2.2.2.1
  have argsA := verifier_arguments_after_hash copiedA.sequence hashA.returns hashA.pc
  have argsB := verifier_arguments_after_hash copiedB.sequence hashB.returns hashB.pc
  have verifyPublic := same.verifier argsA argsB verifyA.input verifyB.input
  obtain ⟨groups, runA, runB⟩ := verifyA.paired verifyB verifyPublic
  have prefixA := argument_observations .verify linked hashedA hashedB (hashA.pc.trans hashB.pc.symm)
  have returnPC := verifyA.call.result.pc.trans
    (verifyPublic.link.trans verifyB.call.result.pc.symm)
  have stack := verifyA.call.result.sp.trans
    (verifyPublic.stack.trans verifyB.call.result.sp.symm)
  have route : returnedA.reg 10#5 = returnedB.reg 10#5 := by
    have refA := (congrArg Secp256k1Verify.reference verifyA.input).trans (linked_reference (inputs s))
    have refB := (congrArg Secp256k1Verify.reference verifyB.input).trans (linked_reference (inputs t))
    have statusA := verifyA.call.result.status
    have statusB := verifyB.call.result.status
    rw [refA, same.result] at statusA
    rw [refB] at statusB
    exact statusA.trans statusB.symm
  have tail := public_tail_observations linked returnedA returnedB returnPC stack
    (by rw [route])
  have tailLength : (TailBlock linked returnedA).length = (TailBlock linked returnedB).length := by
    unfold TailBlock
    rw [route]
  let observedA := wrapperObservations hashedA (Edge.verify.arguments linked) ++ edgeFetch linked .verify ++
    groups.flatten.flatMap nativeObservation ++ wrapperObservations returnedA (TailBlock linked returnedA)
  let observedB := wrapperObservations hashedB (Edge.verify.arguments linked) ++ edgeFetch linked .verify ++
    groups.flatten.flatMap nativeObservation ++ wrapperObservations returnedB (TailBlock linked returnedB)
  have observedEqual : observedA = observedB := by dsimp only [observedA, observedB]; rw [prefixA, tail]
  have clock := body_clock (linked := linked) (tickA := tickA) (tickB := tickB) hashArgsA.2.1 hashArgsB.2.1
  let steps := verifyBodyTick linked (hashEntry linked (Edge.digest.prepare beforeA)) tickA - tickA +
    groups.length + (TailBlock linked returnedA).length
  refine ⟨firstA ++ lastA ++ digestA ++ observedA, steps, ?_, ?_⟩
  · exact ⟨⟨endA, nativeA, hashEndA, domA, chalA, ephA, beforeA, hashedA, returnedA,
      copyA, fourthA, hashA, verifyA, firstA, lastA, digestA, observedA, groups.length, copiedA,
      earlierA, finalCopyA, digestReportA, runA.reports, logicalEqA, rfl, rfl⟩⟩
  · exact ⟨⟨endB, nativeB, hashEndB, domB, chalB, ephB, beforeB, hashedB, returnedB,
      copyB, fourthB, hashB, verifyB, firstB, lastB, digestB, observedB, groups.length, copiedB,
      earlierB, finalCopyB, digestReportB, runB.reports, logicalEqB,
      by rw [prefixEqual, lastEqual, digestEqual, observedEqual], by dsimp only [steps]; rw [clock, tailLength]⟩⟩

end Discv5.IDVerify.RISCV64
