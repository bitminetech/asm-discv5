import Proofs.Discv5IDVerifyRISCV64ThroughVerifier

namespace Discv5.IDVerify.RISCV64

open LeanRV64D
open Crypto.RISCV64 Crypto.RISCV64.SailPort
open Discv5.Hash.RISCV64 (HashSchedule wrapperStack wrapperFrame)
open Discv5.Reseed.RISCV64 (TranslatedMemory PeerWrite)
open Discv5.Imported.Secp256k1Verify.RISCV64 (destination)

theorem invalid_output_from_entry {layout : TranslatedMemory} {ordinary : Addr → Prop}
    {entered m beforeNative hashedNative final : RegisterMachine}
    {initial domain challenge current before hashed returned : CPU} {linked : LinkLayout}
    {copyPeers : ∀ copy, CopyPeers layout ordinary linked copy}
    {prefixPeers hashArgs verifyArgs : List (Option (PeerWrite layout ordinary))}
    {hashCall verifyCall : Option (PeerWrite layout ordinary)}
    {hashPeers : HashSchedule (hashLayout layout (hashEntry linked (Edge.digest.prepare before)))
      ordinary (hashImage linked) (hashCallView layout (hashEntry linked (Edge.digest.prepare before))
        (hashEntry linked (Edge.digest.prepare before)))}
    {verifyEnv : Nat → Option (PeerWrite layout ordinary)}
    {tailPeers : Nat → CPU → List (Option (PeerWrite layout ordinary))}
    (previous : CopyPrefix layout ordinary entered initial linked copyPeers prefixPeers .destination m current)
    (lastCopy : CopyStage layout ordinary entered initial linked .destination
      (copyPeers .destination) m beforeNative current before)
    (copies : CopiedPreimage initial domain challenge current before layout.observed)
    (hash : HashStage layout ordinary linked entered beforeNative hashedNative initial before hashed hashArgs hashCall hashPeers)
    (verify : VerifyStage layout ordinary linked entered hashedNative final initial hashed returned
      verifyArgs verifyCall verifyEnv tailPeers)
    (invalid : reference (inputs initial) = .invalidKey)
    (observed : ∀ p, (output initial).Contains p → layout.observed p)
    (offSaved : ∀ p, (output initial).Contains p → ∀ i < 104, p ≠ frameSP initial + BitVec.ofNat 64 i)
    (offPayload : ∀ p, (output initial).Contains p →
      ∀ i < 155, p ≠ frameSP initial + 112 + BitVec.ofNat 64 i)
    (offHash : ∀ p, (output initial).Contains p →
      let child := hashEntry linked (Edge.digest.prepare before)
      ¬(wrapperStack child).Contains p ∧
      ¬(Crypto.Baseline.Region.mk (wrapperFrame child - 480#64) 480).Contains p ∧
      ¬(Crypto.Baseline.Region.mk (child.reg 12) 32).Contains p) :
    ∀ p, (output initial).Contains p →
      (exitState (statusExit returned)).mem.read8 p = initial.mem.read8 p := by
  let child := verifierEntry linked (linkedAddress linked) (Edge.verify.prepare hashed)
  have outputArgument := congrArg (fun values => values.2.2.2) (Edge.verify.arguments_effect hashed).1
  change (Edge.verify.prepare hashed).reg 13 = hashed.reg 22 at outputArgument
  have outputSaved := (restored_verifier_arguments copies.sequence hash.returns).2.2.2
  have outputPointer : child.reg 13 = initial.reg 14 := by
    rw [show child = verifierEntry linked (linkedAddress linked) (Edge.verify.prepare hashed) from rfl,
      verifierEntry, Edge.entryState]
    simpa (config := {decide := true}) [CPU.put, CPU.reg] using outputArgument.trans outputSaved
  have answer := verify.answer
  rw [invalid] at answer
  intro p inside
  obtain ⟨offWrapper, offSHA, offDigest⟩ := offHash p inside
  have destinationRegion : destination child = output initial := by
    change Crypto.Baseline.Region.mk (child.reg 13) 8 = Crypto.Baseline.Region.mk (initial.reg 14) 8
    rw [outputPointer]
  exact (answer p (by rw [destinationRegion]; exact inside)).trans
    ((hash.frame p offWrapper offSHA offDigest).trans
      (previous.destination_byte lastCopy p (observed p inside) (offSaved p inside) (offPayload p inside)))

end Discv5.IDVerify.RISCV64
