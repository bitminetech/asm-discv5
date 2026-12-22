import Proofs.Discv5IDVerifyX86VerifierEntry

namespace Discv5.IDVerify.X86_64

open X86
open Crypto.Baseline (Authority Region BorrowScope)
open Crypto.HMACSHA256 (stackRegion)
open Crypto.HMACSHA256.X86_64 (ScopedAuthority savedBase)
open Crypto.ChaCha20.X86_64 (execute)
open Crypto.Poly1305.X86_64 (CodeAuthority DataGrants DataPermitted)
open Crypto.X86_64 (DataByte Environment)
open Discv5.Hash.X86_64 (writableStack digestOutput allEvents)
open Discv5.IDVerify.Supplier.X86_64 (stack output)

def outsideDigestWrites (initial : Cpu) (p : Val) : Prop :=
  ¬(Region.mk (initial.regs.get .rsp - 256#64 - 904#64) 904).Contains p ∧
    ¬(Region.mk (initial.regs.get .rsp - 248#64 + 160#64) 32).Contains p

def outsideVerifierWrites (initial : Cpu) (p : Val) : Prop :=
  ¬(stackRegion (initial.regs.get .rsp - 256#64) 1808).Contains p ∧
    ¬(Region.mk (initial.regs.get .r8) 8).Contains p

private theorem verify_setup_grants (s : Cpu) (a : Authority) : DataGrants a verifySetup s := by
  simp only [verifySetup, DataGrants]
  exact ⟨⟨[], rfl, by simp⟩, ⟨⟨[], rfl, by simp⟩, ⟨⟨[], rfl, by simp⟩, ⟨⟨[], rfl, by simp⟩, trivial⟩⟩⟩⟩

private theorem digest_slots {base : Val} {initial child : Cpu} (args : DigestCallState base initial child) (p : Val) :
    (¬(writableStack child).Contains p ∧ ¬(digestOutput child).Contains p) ↔ outsideDigestWrites initial p := by
  unfold outsideDigestWrites writableStack digestOutput
  rw [args.stack, args.output]

private theorem verifier_slots {base : Val} {layout : LinkLayout} {initial child : Cpu}
    (args : VerifyBoundary base layout initial child) (p : Val) :
    (¬(Discv5.IDVerify.Supplier.X86_64.stack child).Contains p ∧
      ¬(Discv5.IDVerify.Supplier.X86_64.output child).Contains p) ↔ outsideVerifierWrites initial p := by
  simp only [outsideVerifierWrites,Crypto.Secp256k1.Verify.X86_64.privateStack,
    Crypto.Secp256k1.Verify.X86_64.resultBuffer, Discv5.IDVerify.Supplier.X86_64.stack, Discv5.IDVerify.Supplier.X86_64.output]
  rw [args.stackPtr, args.outputPtr]

structure VerifierCaller (outer : BorrowScope) (base : Val) (layout : LinkLayout)
    (caller : Authority) (initial : Cpu) : Prop where
  code : CodeAuthority (chunks layout) base caller
  rights : ScopedAuthority outer caller
  imageHeld : ∀ i < Crypto.Keccak256.byteLength (chunks layout), outer.protected (base + BitVec.ofNat 64 i)
  inputsHeld : ∀ p, verifierAddress initial p → outer.protected p
  inputsApart : ∀ p, verifierAddress initial p → OutsideCopyWrites initial p ∧ outsideDigestWrites initial p
  inputsOffPayload : ∀ p, verifierAddress initial p →
    ∀ i < 155, p ≠ initial.regs.get .rsp - 248#64 + BitVec.ofNat 64 i
  saved : ∀ i < 56, outer.protected (savedBase initial + BitVec.ofNat 64 i)
  savedApart : ∀ i < 56, let p := savedBase initial + BitVec.ofNat 64 i
    outsideDigestWrites initial p ∧ outsideVerifierWrites initial p
  imageApart : ∀ i < Crypto.Keccak256.byteLength (chunks layout), let p := base + BitVec.ofNat 64 i
    outsideVerifierWrites initial p ∧ (∀ j < 8, p ≠ (hashLinkRegion initial).base + BitVec.ofNat 64 j)
  linkWrite : ∀ j < 8, let p := (hashLinkRegion initial).base + BitVec.ofNat 64 j
    canonical p = true ∧ caller.writable p
  target : canonical (base + BitVec.ofInt 64 (verifyOffset layout)) = true
  tail : canonical (base + 0xa3#64) = true
  returns : canonical (Verify.returnPC initial) = true
  savedRead : ∀ j, j + 8 ≤ 56 → DataPermitted caller ⟨false, savedBase initial + BitVec.ofNat 64 j, 8⟩

set_option maxRecDepth 25000 in
set_option maxHeartbeats 6000000 in
theorem verifier_from_loader {outer : BorrowScope} {env : Environment outer}
    {base : Val} {layout : LinkLayout} {caller callee : Authority}
    {sha keccak : Val} {shaWord keccakWord : UInt32} {initial domain challenge ephemeral before hashed : Cpu}
    {t td tc te tf : Nat}
    (live : initial.ms = none)
    (first : CopyStage env base layout caller .domain t td initial domain)
    (second : CopyStage env base layout caller .challenge td tc domain challenge)
    (third : CopyStage env base layout caller .ephemeral tc te challenge ephemeral)
    (fourth : CopyStage env base layout caller .destination te tf ephemeral before)
    (hashRun : HashStage env base layout caller sha keccak shaWord keccakWord tf initial before hashed)
    (callerEntry : VerifierCaller outer base layout caller initial)
    (loader : VerifierPlacement outer callee base layout initial)
    (resident : VerifierResident (base + BitVec.ofInt 64 (verifyOffset layout)) initial callee initial.mem) :
    ∃ mem events final,
      let hashChild := Edge.digest.enter layout base (execute digestSetup before)
      let hashTrace := allEvents (hashAddress layout base) sha keccak {hashChild with mem := mem} 155 events
      let tick := tf + (hashCallerTrace layout before).length + hashTrace.length
      ∃ held : ∀ p, (Discv5.Hash.X86_64.scope hashChild 155 (hashAddress layout base) sha keccak).protected p → outer.protected p,
      ∃ owned : ∀ p, (Discv5.Hash.X86_64.scope hashChild 155 (hashAddress layout base) sha keccak).exclusive p → outer.exclusive p,
      Crypto.X86_64.Linked.LinkedSchedule (family base layout) caller env tf before
        (hashCallerTrace layout before) {hashChild with mem := mem} ∧
      Discv5.Hash.X86_64.Runs (hashAddress layout base) sha keccak shaWord keccakWord {hashChild with mem := mem} hashed 155
        (narrowEnvironment env held owned) (tf + (hashCallerTrace layout before).length) events ∧
      mem.readSize .q (hashChild.regs.get .rsp) = base + 0x82#64 ∧
      hashTrace.length ≤ Discv5.Hash.X86_64.instructionBound hashChild ∧
        (∀ e ∈ hashTrace, Discv5.Hash.X86_64.AllowedEvent outer e) ∧
      VerifyStage env base layout caller callee tick initial hashed final := by
  let ready := execute verifySetup hashed
  let child := verifierCall layout base ready
  have copies : CopySequence base initial domain challenge ephemeral before :=
    ⟨first.result, second.result, third.result, fourth.result⟩
  have previous := CopyPrefix.destination (CopyPrefix.ephemeral (CopyPrefix.challenge first) second) third
  have hashArgs := digest_boundary_after_copies previous fourth live
  have verifyArgs := verifier_boundary_after_hash copies live hashRun.abi hashRun.live
  have kept := verifier_resident_from_hash live first second third fourth hashRun loader.image resident
  obtain ⟨entry, rights, held, owned⟩ := verifier_loader_entry verifyArgs loader kept
  have output : Discv5.IDVerify.Supplier.X86_64.output child = ⟨initial.regs.get .r8, 8⟩ := by
    unfold Discv5.IDVerify.Supplier.X86_64.output Crypto.Secp256k1.Verify.X86_64.resultBuffer
    rw [verifyArgs.outputPtr]
  have hashedSP : hashed.regs.get .rsp = initial.regs.get .rsp - 248#64 :=
    (hash_return_registers fourth.result.live hashRun.abi).1.trans
      (copies.arguments live).2.2.2.2.2.2.2.2.2.1
  apply verifier_after_hash_run live first second third fourth hashRun callerEntry.code callerEntry.rights
    callerEntry.imageHeld callerEntry.inputsHeld
    (fun p seen => (callerEntry.inputsApart p seen).1.saved)
    callerEntry.inputsOffPayload _ _
    callerEntry.saved _ _ _ (verify_setup_grants hashed caller) _ callerEntry.target entry rights
    held owned (output.symm ▸ loader.result) _ callerEntry.tail callerEntry.returns callerEntry.savedRead
  · intro p seen i hi
    rw [BitVec.sub_sub]
    exact (callerEntry.inputsApart p seen).1.link i hi
  · intro p seen
    exact (digest_slots hashArgs p).mpr (callerEntry.inputsApart p seen).2
  · intro i inside
    exact (digest_slots hashArgs _).mpr (callerEntry.savedApart i inside).1
  · intro i inside
    exact (verifier_slots verifyArgs _).mpr (callerEntry.savedApart i inside).2
  · intro i inside
    obtain ⟨region, offLink⟩ := callerEntry.imageApart i inside
    obtain ⟨offStack, offOutput⟩ := (verifier_slots verifyArgs _).mpr region
    refine ⟨offStack, offOutput, ?_⟩
    intro j hj
    rw [hashedSP, BitVec.sub_sub]
    exact offLink j hj
  · rintro p ⟨j, inside, rfl⟩
    change j < 8 at inside
    change canonical (child.regs.get .rsp + BitVec.ofNat 64 j) = true ∧
      caller.writable (child.regs.get .rsp + BitVec.ofNat 64 j)
    rw [verifyArgs.stackPtr]
    exact callerEntry.linkWrite j inside
  · intro p inside
    rw [output] at inside
    exact loader.held p (.inr (.inr inside))

end Discv5.IDVerify.X86_64
