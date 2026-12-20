import ImportedProofs.Secp256k1Sign.HashLoansRISCV64
import ImportedProofs.Secp256k1Sign.LaunchRISCV64

namespace Discv5.IDSign.RISCV64

open LeanRV64D
open Crypto.RISCV64 Crypto.RISCV64.SailPort
open AES128GHASH.RV64 (octets)
open Crypto.ARM64.Imported (caller_region_contains_offset)
open Crypto.Baseline (Region)
open Crypto.HMACSHA256 (stackRegion)
open Discv5.Hash.RISCV64 (HashReturn hashReference wrapperStack wrapperFrame HashSchedule)
open Discv5.IDVerify.RISCV64 (hashLayout hashCallView)
open Discv5.Reseed.RISCV64 (TranslatedMemory PeerWrite)
open Discv5.Imported.Secp256k1Sign.Supplier (AtSigner)
set_option maxHeartbeats 5000000
set_option maxRecDepth 30000

theorem restored_arguments {linked : LinkLayout}
    {s domain challenge ephemeral destination returned : CPU}
    (copies : CopySequence s domain challenge ephemeral destination)
    (hash : HashReturn (hashEntry linked (Edge.digest.prepare destination)) returned
      (hashReference (hashEntry linked (Edge.digest.prepare destination)))) :
    returned.reg 9 = s.reg 10 ∧ returned.reg 2 = frameSP s ∧
      returned.reg 22 = s.reg 14 := by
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
    (kept 22 56 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans ?_⟩
  · exact copies.destinationSaved.key.trans (copies.ephemeralSaved.key.trans
      (copies.challengeSaved.key.trans (copies.domainSaved.key.trans entered.key)))
  · exact copies.destinationStack.trans (copies.ephemeralStack.trans
      (copies.challengeStack.trans (copies.domainStack.trans entered.stack)))
  · exact copies.destinationSaved.output.trans (copies.ephemeralSaved.output.trans
      (copies.challengeSaved.output.trans (copies.domainSaved.output.trans entered.output)))


variable {layout : TranslatedMemory} {ordinary : Addr → Prop} {linked : LinkLayout}
    {entered previous final : RegisterMachine} {s domain challenge ephemeral before prior : CPU}
    {peers : List (Option (PeerWrite layout ordinary))} {branchPeer : Option (PeerWrite layout ordinary)}
    {schedule : HashSchedule (hashLayout layout (hashEntry linked (Edge.digest.prepare before)))
      ordinary (hashImage linked) (hashCallView layout (hashEntry linked (Edge.digest.prepare before))
        (hashEntry linked (Edge.digest.prepare before)))}

namespace HashStage
variable (h : HashStage layout ordinary linked entered previous final s before prior peers branchPeer schedule)
    (copies : CopiedPreimage s domain challenge ephemeral before layout.observed)
include h copies

theorem outside (room : 2416 ≤ (s.reg 2).toNat) (p : Addr) (seen : layout.observed p)
    (off : ¬ (stack s).Contains p) : prior.mem.read8 p = s.mem.read8 p := by
  have sp := hash_child_stack (linked := linked) copies.sequence
  have dst := (hash_arguments_from_copies copies.sequence linked).2.2.1
  simp only [stack,stackRegion,Region.Contains] at off
  have away : ∀ i < 104, p ≠ frameSP s + BitVec.ofNat 64 i := by
    intro i hi; unfold frameSP; bv_omega
  have sep : ∀ i < 155, p ≠ frameSP s + 112 + BitVec.ofNat 64 i := by
    intro i hi; unfold frameSP; bv_omega
  have retained := original_memory_through_copies copies.domainCopy copies.challengeCopy
    copies.ephemeralCopy copies.destinationCopy p seen away sep
  apply Eq.trans _ retained.2.2.2.2
  apply h.frame p <;> simp only [wrapperStack,wrapperFrame,sp,dst,frameSP,Region.Contains] <;> bv_omega

theorem prepared (room : 2416 ≤ (s.reg 2).toNat)
    (valid : (callerKey s).Valid) (visible : ∀ p, (callerKey s).Contains p → layout.observed p)
    (separate : (stack s).Disjoint (callerKey s)) :
    AtSigner prior.mem (prior.reg 9) (prior.reg 2 + 272#64) (inputs s) ∧
      prior.reg 2 = frameSP s ∧ prior.reg 9 = s.reg 10 ∧ prior.reg 22 = s.reg 14 := by
  obtain ⟨key,sp,out⟩ := restored_arguments copies.sequence h.returns
  refine ⟨⟨?_,?_⟩,sp,key,out⟩
  · rw [key,caller_key_bytes]
    apply bytes_of_read8
    intro i hi
    have hit := caller_region_contains_offset _ valid i hi
    exact h.outside copies room _ (visible _ hit) (fun near => separate _ ⟨near,hit⟩)
  · have digest := h.digest
    rw [(hash_arguments_from_copies copies.sequence linked).2.2.1] at digest
    rw [sp,linked_digest]
    exact digest

end HashStage
end Discv5.IDSign.RISCV64
