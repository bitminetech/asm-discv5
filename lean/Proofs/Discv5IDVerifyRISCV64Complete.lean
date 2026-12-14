import Proofs.Discv5IDVerifyRISCV64CallSchedule
import Proofs.Discv5IDVerifyRISCV64EntryLoader
import Proofs.Discv5IDVerifyRISCV64HashLoans
import Proofs.Discv5IDVerifyRISCV64InvalidOutput

namespace Discv5.IDVerify.RISCV64

open LeanRV64D
open Crypto.RISCV64 Crypto.RISCV64.SailPort
open Crypto.Baseline (Region)
open AES128GHASH.RV64 (octets)
open Discv5.Copy.RISCV64 (Placement)
open Discv5.Reseed.RISCV64 (TranslatedMemory PeerWrite PeerPlatform VirtualState SamePermission)
open Discv5.RISCV64.LinuxRAM (RAMFrame)
open Discv5.Hash.RISCV64 (RawDigestLoans wrapperFrame wrapperStack)
open Discv5.Imported.Secp256k1Verify.RISCV64 (destination)

structure CopiesLoader (layout : TranslatedMemory) (ordinary : Addr → Prop) (p : Placement)
    (entered : RegisterMachine) (linked : LinkLayout) (initial : CPU) : Prop where
  platform : PeerPlatform layout ordinary entered initial
  view : VirtualState layout entered initial
  pc : initial.pc = linkedAddress linked
  mapping : ∀ a, p.physical a = layout.backing a
  ordinaryRAM : ∀ a, ordinary a → p.ordinary a
  wrapper : CallerCode layout linked initial
  fetch : ∀ j < (image linked).length, (initial.mem.perm (linkedAddress linked + BitVec.ofNat 64 j)).x = true
  stack : ∀ j < 13, (Access.write (frameSP initial + BitVec.ofNat 64 (j * 8)) .double).permitted initial.mem = true
  copies : ∀ copy, ∃ backing, CopyLoader layout ordinary p entered linked initial copy backing

structure HashExclusion (initial : CPU) (p : Addr) : Prop where
  wrapper : ¬(Region.mk (frameSP initial - 448#64) 448).Contains p
  sha : ¬(Region.mk (frameSP initial - 448#64 - 480#64) 480).Contains p
  digest : ¬(Region.mk (frameSP initial + 272#64) 32).Contains p

theorem HashExclusion.at_call {linked : LinkLayout} {initial domain challenge ephemeral before : CPU}
    {p : Addr} (static : HashExclusion initial p) (sequence : CopySequence initial domain challenge ephemeral before) :
    let child := hashEntry linked (Edge.digest.prepare before)
    ¬(wrapperStack child).Contains p ∧ ¬(Region.mk (wrapperFrame child - 480#64) 480).Contains p ∧
      ¬(Region.mk (child.reg 12) 32).Contains p := by
  have sp : (hashEntry linked (Edge.digest.prepare before)).reg 2 = frameSP initial := hash_child_stack sequence
  have dst := (hash_arguments_from_copies sequence linked).2.2.1
  dsimp only
  unfold wrapperStack wrapperFrame
  rw [sp, dst]
  exact ⟨static.wrapper, static.sha, static.digest⟩

structure HashCaller (layout : TranslatedMemory) (ordinary : Addr → Prop) (p : Placement)
    (entered : RegisterMachine) (linked : LinkLayout) (initial : CPU) : Prop where
  domainLoaded : octets initial.mem (initial.pc - 512) 27 = "discovery v5 identity proof".toUTF8.data.toList
  payload : ∀ i < 155, layout.observed (frameSP initial + 112 + BitVec.ofNat 64 i)
  source : ∀ a, preimageInputs initial a → layout.observed a
  offSaves : ∀ a, preimageInputs initial a → ∀ i < 104, a ≠ frameSP initial + BitVec.ofNat 64 i
  offPayload : ∀ a, preimageInputs initial a → ∀ i < 155, a ≠ frameSP initial + 112 + BitVec.ofNat 64 i
  loader : HashImageLoan layout linked initial
  copyImage : HashCopyImage layout ordinary p linked entered initial

structure VerifyCaller (layout : TranslatedMemory) (linked : LinkLayout) (initial : CPU) : Prop where
  wrapperApart : ∀ i < (image linked).length, HashExclusion initial (linkedAddress linked + BitVec.ofNat 64 i)
  visible : ∀ a, verifierInputs initial a → layout.observed a
  offSaves : ∀ a, verifierInputs initial a → ∀ i < 104, a ≠ frameSP initial + BitVec.ofNat 64 i
  offPayload : ∀ a, verifierInputs initial a → ∀ i < 155, a ≠ frameSP initial + 112 + BitVec.ofNat 64 i
  offHash : ∀ a, verifierInputs initial a → HashExclusion initial a
  stackObserved : ∀ a, (Crypto.HMACSHA256.stackRegion (frameSP initial) 1936).Contains a → layout.observed a
  stack : 1936 ≤ (frameSP initial).toNat ∧ (frameSP initial).toNat + 304 ≤ 2^64
  saved : ∀ i < 104, layout.observed (frameSP initial + BitVec.ofNat 64 i)
  returnEven : initial.reg 1 &&& ~~~(1#64) = initial.reg 1
  offOutput : ∀ i < 104, ¬(output initial).Contains (frameSP initial + BitVec.ofNat 64 i)
  placement : VerifierPlacement linked initial
  imageSeparation : VerifierImageSeparation layout linked initial
  imageResident : VerifierResident (linkedAddress linked + Edge.verify.targetOffset linked) initial.mem
  callerOffVerifier : ∀ j < (image linked).length,
    let a := linkedAddress linked + BitVec.ofNat 64 j
    ¬(Crypto.HMACSHA256.stackRegion (frameSP initial) 1936).Contains a ∧ ¬(output initial).Contains a
  readSaved : ∀ i < 13, (Access.read (frameSP initial + BitVec.ofNat 64 (i * 8)) .double).permitted initial.mem = true
  outputObserved : ∀ p, (output initial).Contains p → layout.observed p
  outputOffPayload : ∀ p, (output initial).Contains p →
    ∀ i < 155, p ≠ frameSP initial + 112 + BitVec.ofNat 64 i
  outputOffHash : ∀ p, (output initial).Contains p → HashExclusion initial p

structure Complete (initial final : CPU) : Prop where
  abi : WrapperReturnABI initial final
  status : final.reg 10 = BitVec.ofNat 64 (status (reference (inputs initial)))
  badKey : reference (inputs initial) = .invalidKey →
    ∀ p, (output initial).Contains p → final.mem.read8 p = initial.mem.read8 p
  validKey : ∀ valid, reference (inputs initial) = .checked valid →
    final.mem.read64 (initial.reg 14) = if valid then 1#64 else 0#64

def VerificationTail {layout : TranslatedMemory} {ordinary : Addr → Prop} (linked : LinkLayout)
    (env : Nat → Option (PeerWrite layout ordinary)) (tick : Nat) (child : CPU)
    (entered hashedNative final : RegisterMachine) (initial hashed returned : CPU) : Prop :=
  let argsTick := verifyArgumentsTick linked child tick
  let argsCount := (Edge.verify.arguments linked).length
  let bodyTick := verifyBodyTick linked child tick
  VerifyStage layout ordinary linked entered hashedNative final initial hashed returned
    (peerWindow env argsTick argsCount) (env (argsTick + argsCount)) (fun i => env (bodyTick + i))
    (tailPeersAt linked env bodyTick)

structure ObservedInvocation (layout : TranslatedMemory) (ordinary : Addr → Prop) (linked : LinkLayout)
    (env : Nat → Option (PeerWrite layout ordinary)) (tick : Nat) (entered final : RegisterMachine)
    (initial logical : CPU) : Prop where
  run : ∃ ephemeralEnd beforeNative hashedNative domain challenge ephemeral before hashed returned,
    let child := hashEntry linked (Edge.digest.prepare before)
    let digestTick := digestArgumentsTick linked tick
    let digestArgs := (Edge.digest.arguments linked).length
    CopyPrefix layout ordinary entered initial linked (fun copy => copy.peersAt linked env tick)
      (peerWindow env tick (entryPrefix linked).length) .destination ephemeralEnd ephemeral ∧
    CopyStage layout ordinary entered initial linked .destination (CopyEdge.destination.peersAt linked env tick)
      ephemeralEnd beforeNative ephemeral before ∧
    CopiedPreimage initial domain challenge ephemeral before layout.observed ∧
    HashStage layout ordinary linked entered beforeNative hashedNative initial before hashed
      (peerWindow env digestTick digestArgs) (env (digestTick + digestArgs))
      (scopedHashSchedule (hashImage linked) child env (hashBodyTick linked tick)) ∧
    VerificationTail linked env tick child entered hashedNative final initial hashed returned ∧
    logical = exitState (statusExit returned)
  view : VirtualState layout final logical
  system : SystemRegistersAgree entered final
  ram : RAMFrame ordinary entered final
  result : Complete initial logical

set_option maxRecDepth 50000 in
set_option maxHeartbeats 8000000 in
private theorem finish_from_hash {layout : TranslatedMemory} {ordinary : Addr → Prop} {p : Placement}
    {entered ephemeralEnd beforeNative hashedNative : RegisterMachine} {linked : LinkLayout}
    {initial domain challenge ephemeral before hashed : CPU}
    (env : Nat → Option (PeerWrite layout ordinary)) (tick : Nat)
    (copies : CopiesLoader layout ordinary p entered linked initial)
    (previous : CopyPrefix layout ordinary entered initial linked (fun copy => copy.peersAt linked env tick)
      (peerWindow env tick (entryPrefix linked).length) .destination ephemeralEnd ephemeral)
    (destinationRun : CopyStage layout ordinary entered initial linked .destination
      (CopyEdge.destination.peersAt linked env tick) ephemeralEnd beforeNative ephemeral before)
    (copied : CopiedPreimage initial domain challenge ephemeral before layout.observed)
    (hashRun : let child := hashEntry linked (Edge.digest.prepare before)
      HashStage layout ordinary linked entered beforeNative hashedNative initial before hashed
        (peerWindow env (digestArgumentsTick linked tick) (Edge.digest.arguments linked).length)
        (env (digestArgumentsTick linked tick + (Edge.digest.arguments linked).length))
        (scopedHashSchedule (hashImage linked) child env (hashBodyTick linked tick)))
    (hashLoader : HashImageLoan layout linked initial)
    (verify : VerifyCaller layout linked initial) :
    ∃ final returned,
      VerificationTail linked env tick (hashEntry linked (Edge.digest.prepare before)) entered hashedNative final
        initial hashed returned ∧ Complete initial (exitState (statusExit returned)) := by
  have sequence := copied.sequence
  let callee := verifierEntry linked (linkedAddress linked) (Edge.verify.prepare hashed)
  have args := verifier_arguments_after_hash sequence hashRun.returns hashRun.pc
  have out : destination callee = output initial := by
    change Region.mk (callee.reg 13) 8 = Region.mk (initial.reg 14) 8
    rw [args.outputPtr]
  have stack : Discv5.Imported.Secp256k1Verify.RISCV64.stack callee =
      Crypto.HMACSHA256.stackRegion (frameSP initial) 1936 := by
    unfold Discv5.Imported.Secp256k1Verify.RISCV64.stack
    rw [args.stackPtr]
  have scopeSeen : ∀ a, (verifierBorrow linked initial).protected a → layout.observed a := by
    intro a inside
    rcases inside with ((code | key | digest | sig) | (stack | dest))
    · exact verify.imageSeparation.observed a code
    · obtain ⟨i, fit, rfl⟩ := Discv5.RISCV64.LinkedFetch.region_offset_exists (region := (⟨initial.reg 10, 33⟩ : Discv5.Baseline.Region)) verify.placement.key key
      exact verify.visible _ (.inl ⟨i, fit, rfl⟩)
    · obtain ⟨i, fit, rfl⟩ := Discv5.RISCV64.LinkedFetch.region_offset_exists (region := (⟨frameSP initial + 272#64, 32⟩ : Discv5.Baseline.Region)) verify.placement.digest digest
      exact hashLoader.output ⟨i, fit⟩
    · obtain ⟨i, fit, rfl⟩ := Discv5.RISCV64.LinkedFetch.region_offset_exists (region := (⟨initial.reg 12 + 96#64, 64⟩ : Discv5.Baseline.Region)) verify.placement.signature sig
      exact verify.visible _ (.inr ⟨i, fit, rfl⟩)
    · exact verify.stackObserved a stack
    · exact verify.outputObserved a dest
  obtain ⟨final, returned, result⟩ := verifier_after_hash_stage env tick copies.platform previous destinationRun copied
    hashRun copies.wrapper (fun i hi => (verify.wrapperApart i hi).at_call sequence) verify.visible verify.offSaves
      verify.offPayload (fun a ha => (verify.offHash a ha).at_call sequence) verify.stack verify.saved verify.returnEven
      (fun i hi => by rw [out]; exact verify.offOutput i hi) verify.placement verify.imageSeparation scopeSeen verify.imageResident
      copies.fetch (fun j hj => by dsimp only; rw [stack, out]; exact verify.callerOffVerifier j hj) verify.readSaved
  refine ⟨final, returned, result, result.abi, result.status, ?_, ?_⟩
  · intro invalid
    have savedApart (a) (ha : (output initial).Contains a) (i) (hi : i < 104) :
        a ≠ frameSP initial + BitVec.ofNat 64 i :=
      fun eq => verify.offOutput i hi (eq ▸ ha)
    exact invalid_output_from_entry previous destinationRun copied hashRun result invalid verify.outputObserved
      savedApart verify.outputOffPayload (fun a ha => (verify.outputOffHash a ha).at_call sequence)
  · intro valid decision
    have answer := result.answer
    rwa [decision] at answer

private theorem hash_sha_entry {layout : TranslatedMemory} {ordinary : Addr → Prop}
    {linked : LinkLayout} {initial domain challenge ephemeral before : CPU}
    (sequence : CopySequence initial domain challenge ephemeral before)
    (loan : let child := hashEntry linked (Edge.digest.prepare before)
      SHAOnlyHashLoans (hashImage linked) (hashCallView layout child child)) (native : RegisterMachine) :
    let child := hashEntry linked (Edge.digest.prepare before)
    RawDigestLoans (hashLayout layout child) ordinary (hashImage linked) (hashCallView layout child child) native := by
  have selected := (hash_arguments_from_copies sequence linked).2.2.2.1
  exact loan.admit selected

set_option maxRecDepth 50000 in
set_option maxHeartbeats 8000000 in
theorem run_from_loader {layout : TranslatedMemory} {ordinary : Addr → Prop} {p : Placement}
    {entered : RegisterMachine} {linked : LinkLayout} {initial : CPU}
    (env : Nat → Option (PeerWrite layout ordinary)) (tick : Nat)
    (copies : CopiesLoader layout ordinary p entered linked initial)
    (hash : HashCaller layout ordinary p entered linked initial)
    (sha : HashSHAImage layout linked initial)
    (verify : VerifyCaller layout linked initial) :
    ∃ final logical, ObservedInvocation layout ordinary linked env tick entered final initial logical := by
  let prefixPeers := peerWindow env tick (entryPrefix linked).length
  let peers := fun copy : CopyEdge => copy.peersAt linked env tick
  obtain ⟨prefixEnd, domainEnd, challengeEnd, ephemeralEnd, beforeNative, domain, challenge, ephemeral, before,
    ranPrefix, domainRun, challengeRun, ephemeralRun, destinationRun, sequence, wroteDomain, wroteChallenge,
    wroteEphemeral, wroteDestination⟩ := copies_from_loader copies.platform copies.view copies.pc copies.mapping
      copies.ordinaryRAM copies.wrapper copies.fetch copies.stack prefixPeers (peerWindow_length ..) peers copies.copies
  have previous : CopyPrefix layout ordinary entered initial linked peers prefixPeers .destination ephemeralEnd ephemeral :=
    .destination (.ephemeral (.challenge (.start ranPrefix) domainRun) challengeRun) ephemeralRun
  have copied : CopiedPreimage initial domain challenge ephemeral before layout.observed :=
    ⟨sequence, wroteDomain, wroteChallenge, wroteEphemeral, wroteDestination⟩
  obtain ⟨hashedNative, hashed, hashRun⟩ := hash_after_copies env tick copies.platform previous destinationRun copied
    copies.wrapper hash.domainLoaded hash.payload hash.source hash.offSaves hash.offPayload hash.loader.output
    hash.loader hash.copyImage (hash_sha_entry sequence (sha.after_copies previous destinationRun sequence))
  obtain ⟨final, returned, ran, completed⟩ :=
    finish_from_hash env tick copies previous destinationRun copied hashRun hash.loader verify
  exact ⟨final, exitState (statusExit returned),
    ⟨⟨ephemeralEnd, beforeNative, hashedNative, domain, challenge, ephemeral, before, hashed, returned,
      previous, destinationRun, copied, hashRun, ran, rfl⟩, ran.view, ran.system, ran.ram, completed⟩⟩

end Discv5.IDVerify.RISCV64
