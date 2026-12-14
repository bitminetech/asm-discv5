import Proofs.Discv5IDVerifyRISCV64CopiesRun
import Proofs.Discv5IDVerifyRISCV64HashRun
import Proofs.Discv5IDVerifyRISCV64VerifyRun
import Proofs.Discv5IDVerifyRISCV64ReturnABI

namespace Discv5.IDVerify.RISCV64

open Crypto.RISCV64 Crypto.RISCV64.SailPort
open AES128GHASH.RV64 (octets)
open Discv5.Hash.RISCV64 (HashReturn hashReference wrapperStack wrapperFrame)
open Discv5.Imported.Secp256k1Verify.RISCV64 (UserResult destination)
open Discv5.Imported

structure CopiedPreimage (initial domain challenge ephemeral destination : CPU) (observed : Addr → Prop) : Prop where
  sequence : CopySequence initial domain challenge ephemeral destination
  domainCopy : PayloadWrite (entryState initial) domain observed (frameSP initial + 112) (initial.pc - 512) 27
  challengeCopy : PayloadWrite domain challenge observed (frameSP initial + 112 + 27) (initial.reg 11) 63
  ephemeralCopy : PayloadWrite challenge ephemeral observed (frameSP initial + 112 + 90) (initial.reg 12 + 160) 33
  destinationCopy : PayloadWrite ephemeral destination observed (frameSP initial + 112 + 123) (initial.reg 13) 32

def hashFrame {linked : LinkLayout} (before after : CPU) (a : Addr) : Prop :=
  let child := hashEntry linked (Edge.digest.prepare before)
  ¬(wrapperStack child).Contains a →
    ¬(Crypto.Baseline.Region.mk (wrapperFrame child - 480#64) 480).Contains a →
    ¬(Crypto.Baseline.Region.mk (child.reg 12) 32).Contains a →
    after.mem.read8 a = before.mem.read8 a

theorem hash_child_stack {linked : LinkLayout} {initial domain challenge ephemeral before : CPU}
    (copies : CopySequence initial domain challenge ephemeral before) :
    (hashEntry linked (Edge.digest.prepare before)).reg 2 = frameSP initial := by
  rw [hashEntry]
  exact (Edge.digest.entry_preserves_register linked (linkedAddress linked) before 2
    (by decide) (by decide) (by decide) (by decide) (by decide)).trans
      (copies.destinationStack.trans (copies.ephemeralStack.trans
        (copies.challengeStack.trans (copies.domainStack.trans (entry_effect initial).stack))))

theorem verifier_after_hash {linked : LinkLayout} {initial domain challenge ephemeral before hashed : CPU}
    {observed : Addr → Prop}
    (copies : CopiedPreimage initial domain challenge ephemeral before observed)
    (hash : HashReturn (hashEntry linked (Edge.digest.prepare before)) hashed
      (hashReference (hashEntry linked (Edge.digest.prepare before))))
    (digest : octets hashed.mem ((hashEntry linked (Edge.digest.prepare before)).reg 12) 32 =
      (inputs initial).digest.toList)
    (visible : ∀ a, verifierInputs initial a → observed a)
    (offSaves : ∀ a, verifierInputs initial a → ∀ i < 104, a ≠ frameSP initial + BitVec.ofNat 64 i)
    (offPayload : ∀ a, verifierInputs initial a → ∀ i < 155, a ≠ frameSP initial + 112 + BitVec.ofNat 64 i)
    (offHash : ∀ a, verifierInputs initial a →
      let child := hashEntry linked (Edge.digest.prepare before)
      ¬(wrapperStack child).Contains a ∧
      ¬(Crypto.Baseline.Region.mk (wrapperFrame child - 480#64) 480).Contains a ∧
      ¬(Crypto.Baseline.Region.mk (child.reg 12) 32).Contains a)
    (framed : ∀ a, hashFrame (linked := linked) before hashed a) :
    let child := verifierEntry linked (linkedAddress linked) (Edge.verify.prepare hashed)
    Secp256k1Verify.RISCV64.nativeInput child =
      Secp256k1Verify.inputOfBytes (inputs initial).publicKey.toList (inputs initial).digest.toList
        (inputs initial).signature.data.toList ∧
      child.reg 13 = initial.reg 14 := by
  obtain ⟨key, signature⟩ := verifier_bytes_through_hash visible offSaves offPayload offHash
    copies.domainCopy copies.challengeCopy copies.ephemeralCopy copies.destinationCopy framed
  exact verifier_input_after_hash copies.sequence hash digest key signature

set_option maxRecDepth 30000 in
set_option maxHeartbeats 4000000 in
theorem abi_after_hash_and_verifier {linked : LinkLayout}
    {initial domain challenge ephemeral before hashed returned : CPU} {observed : Addr → Prop}
    (copies : CopiedPreimage initial domain challenge ephemeral before observed)
    (hash : HashReturn (hashEntry linked (Edge.digest.prepare before)) hashed
      (hashReference (hashEntry linked (Edge.digest.prepare before))))
    (hashedGP : hashed.reg 3 = before.reg 3) (hashedTP : hashed.reg 4 = before.reg 4)
    (hashPreserves : ∀ a, hashFrame (linked := linked) before hashed a)
    (loadedStack : 1936 ≤ (frameSP initial).toNat ∧ (frameSP initial).toNat + 304 ≤ 2^64)
    (visible : ∀ i < 104, observed (frameSP initial + BitVec.ofNat 64 i))
    (returnEven : initial.reg 1 &&& ~~~(1#64) = initial.reg 1)
    (verified : UserResult (verifierEntry linked (linkedAddress linked) (Edge.verify.prepare hashed)) returned)
    (outputApart : ∀ i < 104,
      ¬(destination (verifierEntry linked (linkedAddress linked) (Edge.verify.prepare hashed))).Contains
        (frameSP initial + BitVec.ofNat 64 i))
    (verifyPreserves : let child := verifierEntry linked (linkedAddress linked) (Edge.verify.prepare hashed)
      ∀ a, observed a → ¬(Secp256k1Verify.RISCV64.stack child).Contains a → ¬(destination child).Contains a →
        (exitState (statusExit returned)).mem.read8 a = hashed.mem.read8 a) :
    WrapperReturnABI initial (exitState (statusExit returned)) := by
  obtain ⟨copyGP, copyTP⟩ := copies.sequence.abi_registers
  have hashSP := hash_child_stack (linked := linked) copies.sequence
  have digest := (hash_arguments_from_copies copies.sequence linked).2.2.1
  have copied := saved_memory_through_copies visible copies.domainCopy copies.challengeCopy
    copies.ephemeralCopy copies.destinationCopy
  have hashedFrame := saved_memory_through_hash hashSP digest (by omega) loadedStack.2 copied hashPreserves
  let base := linkedAddress linked
  let child := verifierEntry linked base (Edge.verify.prepare hashed)
  have preservedReg (r : Reg) (notLink : r ≠ 1) (a : r ≠ 10) (b : r ≠ 11) (c : r ≠ 12) (d : r ≠ 13) :
      child.reg r = hashed.reg r := by
    rw [show child = verifierEntry linked base (Edge.verify.prepare hashed) from rfl, verifierEntry]
    exact Edge.verify.entry_preserves_register linked base hashed r notLink a b c d
  have sp := (preservedReg 2 (by decide) (by decide) (by decide) (by decide) (by decide)).trans (hash.sp.trans hashSP)
  have gp := (preservedReg 3 (by decide) (by decide) (by decide) (by decide) (by decide)).trans (hashedGP.trans copyGP)
  have tp := (preservedReg 4 (by decide) (by decide) (by decide) (by decide) (by decide)).trans (hashedTP.trans copyTP)
  have restored := saved_memory_through_verifier (final := exitState (statusExit returned)) sp loadedStack.1 (by have := loadedStack.2; omega)
    visible outputApart hashedFrame verifyPreserves
  exact restored_abi_after_verifier verified sp gp tp returnEven restored

end Discv5.IDVerify.RISCV64
