import Proofs.Discv5IDVerifyRISCV64HashReturn
import Proofs.Discv5IDVerifyRISCV64Reference

namespace Discv5.IDVerify.RISCV64

set_option maxRecDepth 20000

open LeanRV64D
open Crypto.RISCV64 Crypto.RISCV64.SailPort
open AES128GHASH.RV64 (octets)
open Discv5.Imported
open Discv5.Reseed.RISCV64 (TranslatedMemory VirtualState SamePermission)
open Discv5.RISCV64.LinuxRAM (RAMFrame)
open Discv5.Copy.RISCV64 (Placement)
open Discv5.Hash.RISCV64 (NativeEntry HashSchedule HashNativeRun HashReturn hashReference hashMessage wrapperStack wrapperFrame)

theorem hash_boundary {linked : Discv5.Hash.RISCV64.LinkedImage} {s : CPU} {input : Input}
    {layout : TranslatedMemory} {ordinary : Addr → Prop} {placement : Placement}
    {m : RegisterMachine}
    (entry : NativeEntry layout ordinary placement linked s m)
    (schedule : HashSchedule layout ordinary linked s)
    (sha : s.reg 13 = 0)
    (payload : (hashMessage s).bytes = input.preimage)
    (observed : ∀ i : Fin 32,
      layout.observed (s.reg 12 + BitVec.ofNat 64 i.val)) :
    let child := s
    ∃ final events out,
      HashNativeRun layout ordinary linked child schedule m events final ∧
      VirtualState layout final out ∧ SystemRegistersAgree m final ∧ RAMFrame ordinary m final ∧
      SamePermission child out ∧ HashReturn child out (hashReference child) ∧
      out.reg 3 = child.reg 3 ∧ out.reg 4 = child.reg 4 ∧
      octets out.mem (child.reg 12) 32 = input.digest.toList ∧
      (∀ a, ¬(wrapperStack child).Contains a →
        ¬(Crypto.Baseline.Region.mk (wrapperFrame child - 480#64) 480).Contains a →
        ¬(Crypto.Baseline.Region.mk (child.reg 12) 32).Contains a →
        out.mem.read8 a = child.mem.read8 a) ∧
      Discv5.Reseed.RISCV64.KeepsEager child.mem out.mem := by
  obtain ⟨final, events, run, _, digest, _, _⟩ := hash_completed entry sha schedule
  obtain ⟨out, view, system, ram, permissions, returned, gp, tp, frame, eager⟩ := sha_hash_return_frame entry schedule run sha
  exact ⟨final, events, out, run, view, system, ram, permissions, returned, gp, tp,
    hash_return_digest_octets view observed (hash_matches_preimage digest sha payload), frame, eager⟩

theorem restored_verifier_arguments {linked : LinkLayout}
    {s domain challenge ephemeral destination returned : CPU}
    (copies : CopySequence s domain challenge ephemeral destination)
    (hash : HashReturn (hashEntry linked (Edge.digest.prepare destination)) returned
      (hashReference (hashEntry linked (Edge.digest.prepare destination)))) :
    returned.reg 9 = s.reg 10 ∧ returned.reg 2 = frameSP s ∧
      returned.reg 18 = s.reg 12 ∧ returned.reg 22 = s.reg 14 := by
  have entered := entry_effect s
  have setup := (Edge.digest.arguments_effect destination).2.1
  have same (r : Reg) (notLink : r ≠ 1) (a : r ≠ 10) (b : r ≠ 11) (c : r ≠ 12) (d : r ≠ 13) :
      (hashEntry linked (Edge.digest.prepare destination)).reg r = destination.reg r := by
    rw [hashEntry, Edge.entryState]
    have link : (1 : Nat) ≠ r.toNat :=
      fun h => notLink (BitVec.eq_of_toNat_eq h.symm)
    have link' : r.toNat ≠ (1 : Nat) := Ne.symm link
    simpa [CPU.put, CPU.reg, link, link'] using setup r a b c d
  have kept (r : Reg) (off : Nat)
      (location : (r, off) ∈ Discv5.Hash.RISCV64.saveLocations) (nonzero : r ≠ 0) (notLink : r ≠ 1)
      (a : r ≠ 10) (b : r ≠ 11) (c : r ≠ 12) (d : r ≠ 13) :
      returned.reg r = destination.reg r :=
    (hash.saved (r, off) location nonzero).trans (same r notLink a b c d)
  refine ⟨(kept 9 16 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans ?_,
    hash.sp.trans ((same 2 (by decide) (by decide) (by decide) (by decide) (by decide)).trans ?_),
    (kept 18 24 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans ?_,
    (kept 22 56 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans ?_⟩
  · exact copies.destinationSaved.key.trans (copies.ephemeralSaved.key.trans
      (copies.challengeSaved.key.trans (copies.domainSaved.key.trans entered.key)))
  · exact copies.destinationStack.trans (copies.ephemeralStack.trans
      (copies.challengeStack.trans (copies.domainStack.trans entered.stack)))
  · exact copies.destinationSaved.header.trans (copies.ephemeralSaved.header.trans
      (copies.challengeSaved.header.trans (copies.domainSaved.header.trans entered.header)))
  · exact copies.destinationSaved.output.trans (copies.ephemeralSaved.output.trans
      (copies.challengeSaved.output.trans (copies.domainSaved.output.trans entered.valid)))

theorem verifier_prepared_input (linked : LinkLayout) (base : Addr) (parent : CPU) (input : Input)
    (key : octets parent.mem (parent.reg 9) 33 = input.publicKey.toList)
    (digest : octets parent.mem (parent.reg 2 + 272#64) 32 = input.digest.toList)
    (signature : octets parent.mem (parent.reg 18 + 96#64) 64 = input.signature.data.toList) :
    let child := verifierEntry linked base (Edge.verify.prepare parent)
    Secp256k1Verify.RISCV64.nativeInput child =
      Secp256k1Verify.inputOfBytes input.publicKey.toList input.digest.toList input.signature.data.toList := by
  have set := Edge.arguments_effect .verify parent
  have keyAddress := congrArg Prod.fst set.1
  have digestAddress := congrArg (fun v => v.2.1) set.1
  have signatureAddress := congrArg (fun v => v.2.2.1) set.1
  change (Edge.verify.prepare parent).reg 10 = parent.reg 9 at keyAddress
  change (Edge.verify.prepare parent).reg 11 = parent.reg 2 + 272#64 at digestAddress
  change (Edge.verify.prepare parent).reg 12 = parent.reg 18 + 96#64 at signatureAddress
  apply linked_native_input
  · simpa (config := {decide := true})
      [verifierEntry, Edge.entryState, CPU.put, CPU.reg, set.2.2] using
        (show octets parent.mem ((Edge.verify.prepare parent).reg 10) 33 = _ by rw [keyAddress]; exact key)
  · simpa (config := {decide := true})
      [verifierEntry, Edge.entryState, CPU.put, CPU.reg, set.2.2] using
        (show octets parent.mem ((Edge.verify.prepare parent).reg 11) 32 = _ by rw [digestAddress]; exact digest)
  · simpa (config := {decide := true})
      [verifierEntry, Edge.entryState, CPU.put, CPU.reg, set.2.2] using
        (show octets parent.mem ((Edge.verify.prepare parent).reg 12) 64 = _ by rw [signatureAddress]; exact signature)

theorem verifier_input_after_hash {linked : LinkLayout}
    {s domain challenge ephemeral destination returned : CPU}
    (copies : CopySequence s domain challenge ephemeral destination)
    (hash : HashReturn (hashEntry linked (Edge.digest.prepare destination)) returned
      (hashReference (hashEntry linked (Edge.digest.prepare destination))))
    (digest : octets returned.mem ((hashEntry linked (Edge.digest.prepare destination)).reg 12) 32 =
      (inputs s).digest.toList)
    (key : octets returned.mem (s.reg 10) 33 = octets s.mem (s.reg 10) 33)
    (signature : octets returned.mem (s.reg 12 + 96#64) 64 = octets s.mem (s.reg 12 + 96#64) 64) :
    let child := verifierEntry linked (linkedAddress linked) (Edge.verify.prepare returned)
    Secp256k1Verify.RISCV64.nativeInput child =
      Secp256k1Verify.inputOfBytes (inputs s).publicKey.toList (inputs s).digest.toList (inputs s).signature.data.toList ∧
    child.reg 13 = s.reg 14 := by
  obtain ⟨keyPtr, stack, header, output⟩ := restored_verifier_arguments copies hash
  have digestPtr := (hash_arguments_from_copies copies linked).2.2.1
  have outputArg := congrArg (fun values => values.2.2.2) (Edge.verify.arguments_effect returned).1
  change (Edge.verify.prepare returned).reg 13 = returned.reg 22 at outputArg
  refine ⟨verifier_prepared_input linked (linkedAddress linked) returned (inputs s) ?_ ?_ ?_, ?_⟩
  · rw [keyPtr, caller_key_bytes]
    exact key
  · rw [stack]
    rw [digestPtr] at digest
    exact digest
  · rw [header, caller_signature_bytes]
    exact signature
  · rw [verifierEntry, Edge.entryState]
    simpa (config := {decide := true}) [CPU.put, CPU.reg] using outputArg.trans output

end Discv5.IDVerify.RISCV64
