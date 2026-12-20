import ImportedProofs.Secp256k1Sign.TraceRISCV64
import ImportedProofs.Secp256k1Sign.ObservationsRISCV64

namespace Discv5.IDSign.RISCV64

open LeanRV64D
open Crypto.RISCV64 Crypto.RISCV64.SailPort
open Discv5.Reseed.RISCV64 (TranslatedMemory PeerWrite nativeCopyObservation)
open Discv5.Copy.RISCV64 (publicTrace)

structure PublicInput (s t : CPU) : Prop where
  pc : s.pc = t.pc
  stack : s.reg 2 = t.reg 2
  keyAddress : s.reg 10 = t.reg 10
  challengeAddress : s.reg 11 = t.reg 11
  ephemeralAddress : s.reg 12 = t.reg 12
  destinationAddress : s.reg 13 = t.reg 13
  resultAddress : s.reg 14 = t.reg 14

def copyObservation (linked : LinkLayout) (copy : CopyEdge) (s : CPU) : List Access :=
  wrapperObservations s (copy.edge.arguments linked) ++ edgeFetch linked copy.edge ++
    (publicTrace (copy.address linked (linkedAddress linked)) copy.size
      (copy.edge.argumentValues s).1 (copy.edge.argumentValues s).2.1).flatMap nativeCopyObservation

theorem CopyReports.observe {layout : TranslatedMemory} {ordinary : Addr → Prop} {entered : RegisterMachine}
    {linked : LinkLayout} {initial : CPU} {copy : CopyEdge} {peers : CopyPeers layout ordinary linked copy}
    {m final : RegisterMachine} {s t : CPU}
    {run : CopyStage layout ordinary entered initial linked copy peers m final s t} {trace : List Access}
    (reported : CopyReports run trace) : trace = copyObservation linked copy s := by
  obtain ⟨_, _, _, _, _, _, _, _, exactEvents, exactTrace, _⟩ := reported
  rw [exactTrace, exactEvents]
  rfl

theorem copy_observations (linked : LinkLayout) (copy : CopyEdge) (s t : CPU)
    (pc : s.pc = t.pc) (dst : (copy.edge.argumentValues s).1 = (copy.edge.argumentValues t).1)
    (src : (copy.edge.argumentValues s).2.1 = (copy.edge.argumentValues t).2.1) :
    copyObservation linked copy s = copyObservation linked copy t := by
  simp only [copyObservation, argument_observations copy.edge linked s t pc, dst, src]

theorem CopyPrefixReports.split {layout : TranslatedMemory} {ordinary : Addr → Prop} {entered : RegisterMachine}
    {linked : LinkLayout} {initial : CPU} {peers : ∀ copy, CopyPeers layout ordinary linked copy}
    {prefixPeers : List (Option (PeerWrite layout ordinary))} {m n : RegisterMachine} {last endState : CPU}
    {prefixRun : CopyPrefix layout ordinary entered initial linked peers prefixPeers .destination m last}
    {fourth : CopyStage layout ordinary entered initial linked .destination (peers .destination) m n last endState}
    {a b : List Access} (left : CopyPrefixReports prefixRun a) (right : CopyReports fourth b) :
    ∃ domain challenge,
      CopySequence initial domain challenge last endState ∧
      domain.pc = linkedAddress linked + CopyEdge.domain.resume ∧
      challenge.pc = linkedAddress linked + CopyEdge.challenge.resume ∧
      last.pc = linkedAddress linked + CopyEdge.ephemeral.resume ∧
      a = ((wrapperObservations initial (entryPrefix linked) ++ copyObservation linked .domain (entryState initial)) ++
        copyObservation linked .challenge domain) ++ copyObservation linked .ephemeral challenge ∧
      b = copyObservation linked .destination last := by
  cases left with
  | @ephemeral _ _ challenge last _ _ prior run3 left3 right3 =>
    cases left3 with
    | @challenge _ _ domain challenge _ _ prior run2 left2 right2 =>
      cases left2 with
      | @domain _ _ domain _ _ prior run1 left1 right1 =>
        cases left1
        exact ⟨domain, challenge, ⟨run1.cursor, run1.registers, run1.stack,
          run2.cursor, run2.registers, run2.stack, run3.cursor, run3.registers, run3.stack,
          fourth.cursor, fourth.registers, fourth.stack⟩, run1.pc, run2.pc, run3.pc,
          by rw [right1.observe, right2.observe, right3.observe], right.observe⟩

theorem PublicInput.copies {linked : LinkLayout} {s t a b c d e f outA outB : CPU}
    (same : PublicInput s t) (left : CopySequence s a b c outA) (right : CopySequence t d e f outB)
    (pcA : a.pc = d.pc) (pcB : b.pc = e.pc) (pcC : c.pc = f.pc) :
    copyObservation linked .domain (entryState s) = copyObservation linked .domain (entryState t) ∧
    copyObservation linked .challenge a = copyObservation linked .challenge d ∧
    copyObservation linked .ephemeral b = copyObservation linked .ephemeral e ∧
    copyObservation linked .destination c = copyObservation linked .destination f := by
  have frame : frameSP s = frameSP t := by simp only [frameSP, same.stack]
  obtain ⟨dst1, src1, dst2, src2, dst3, src3, dst4, src4, _⟩ := left.arguments
  obtain ⟨out1, in1, out2, in2, out3, in3, out4, in4, _⟩ := right.arguments
  refine ⟨copy_observations linked .domain _ _ ?_ ?_ ?_, copy_observations linked .challenge _ _ pcA ?_ ?_,
    copy_observations linked .ephemeral _ _ pcB ?_ ?_, copy_observations linked .destination _ _ pcC ?_ ?_⟩
  · rw [(entry_effect s).pc, (entry_effect t).pc, same.pc]
  · rw [CopyEdge.edge, dst1, out1, frame]
  · rw [CopyEdge.edge, src1, in1, same.pc]
  · rw [CopyEdge.edge, dst2, out2, frame]
  · rw [CopyEdge.edge, src2, in2, same.challengeAddress]
  · rw [CopyEdge.edge, dst3, out3, frame]
  · rw [CopyEdge.edge, src3, in3, same.ephemeralAddress]
  · rw [CopyEdge.edge, dst4, out4, frame]
  · rw [CopyEdge.edge, src4, in4, same.destinationAddress]

end Discv5.IDSign.RISCV64
