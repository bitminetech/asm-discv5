import ImportedProofs.Secp256k1Sign.CompleteRISCV64
import ImportedProofs.Secp256k1Sign.HashLoansRISCV64
import ImportedProofs.Secp256k1Sign.EntryLoaderRISCV64

namespace Discv5.IDSign.RISCV64
open LeanRV64D
open Crypto.RISCV64 Crypto.RISCV64.SailPort
open Crypto.Baseline (BorrowScope)
open Discv5.Reseed.RISCV64 (TranslatedMemory PeerWrite PeerPlatform SamePermission KeepsEager
  NativeEffects applyPeer PeerLocalPath VirtualState)
open Discv5.IDVerify.RISCV64 (peerWindow peerWindow_length)
open Discv5.RISCV64.LinuxRAM (RAMFrame)
set_option maxHeartbeats 5500000
set_option maxRecDepth 34000

variable {layout : TranslatedMemory} {ordinary : Addr → Prop} {linked : LinkLayout}
    {env : Nat → Option (PeerWrite layout ordinary)} {tick : Nat}
    {entered m previous final : RegisterMachine} {s domain challenge ephemeral before prior : CPU}
    {scope : BorrowScope}


open Discv5.Copy.RISCV64 (Placement)
open AES128GHASH.RV64 (octets)
open Discv5.Hash.RISCV64 (RawDigestLoans)
open Discv5.IDVerify.RISCV64 (SHAOnlyHashLoans hashLayout hashCallView)

structure CopiesLoader (layout : TranslatedMemory) (ordinary : Addr → Prop) (p : Placement)
    (entered : RegisterMachine) (linked : LinkLayout) (initial : CPU) : Prop where
  platform : PeerPlatform layout ordinary entered initial
  view : VirtualState layout entered initial
  pc : initial.pc = linkedAddress linked
  mapping : ∀ a, p.physical a = layout.backing a
  ordinaryRAM : ∀ a, ordinary a → p.ordinary a
  stack : ∀ j < 13, (Access.write (frameSP initial + BitVec.ofNat 64 (j * 8)) .double).permitted initial.mem = true
  copies : ∀ copy, ∃ backing, CopyLoader layout ordinary p entered linked initial copy backing

structure HashCaller (layout : TranslatedMemory) (ordinary : Addr → Prop) (p : Placement)
    (entered : RegisterMachine) (linked : LinkLayout) (initial : CPU) : Prop where
  domainLoaded : octets initial.mem (initial.pc - 368) 27 = "discovery v5 identity proof".toUTF8.data.toList
  payload : ∀ i < 155, layout.observed (frameSP initial + 112 + BitVec.ofNat 64 i)
  source : ∀ a, preimageInputs initial a → layout.observed a
  offSaves : ∀ a, preimageInputs initial a → ∀ i < 104, a ≠ frameSP initial + BitVec.ofNat 64 i
  offPayload : ∀ a, preimageInputs initial a → ∀ i < 155, a ≠ frameSP initial + 112 + BitVec.ofNat 64 i
  loader : HashImageLoan layout linked initial
  copyImage : HashCopyImage layout ordinary p linked entered initial

theorem hash_sha_entry {layout : TranslatedMemory} {ordinary : Addr → Prop}
    {linked : LinkLayout} {initial domain challenge ephemeral before : CPU}
    (sequence : CopySequence initial domain challenge ephemeral before)
    (loan : let child := hashEntry linked (Edge.digest.prepare before)
      SHAOnlyHashLoans (hashImage linked) (hashCallView layout child child)) (native : RegisterMachine) :
    let child := hashEntry linked (Edge.digest.prepare before)
    RawDigestLoans (hashLayout layout child) ordinary (hashImage linked) (hashCallView layout child child) native := by
  have selected := (hash_arguments_from_copies sequence linked).2.2.2.1
  exact ⟨loan.restore, fun _ => ⟨loan.access,loan.caller,loan.disjoint⟩,
    fun nonSHA => (nonSHA selected).elim⟩

structure Resources (layout : TranslatedMemory) (ordinary : Addr → Prop) (p : Placement)
    (entered : RegisterMachine) (linked : LinkLayout) (initial : CPU) (scope : BorrowScope) : Prop where
  copies : CopiesLoader layout ordinary p entered linked initial
  hash : HashCaller layout ordinary p entered linked initial
  sha : HashSHAImage layout linked initial
  signer : SignLoader layout linked initial scope
  tail : TailLoader layout linked initial
  visible : ∀ q, (output initial).Contains q → layout.observed q
  even : initial.reg 1 &&& ~~~(1#64) = initial.reg 1

theorem Resources.prefix {p : Placement} {initial : CPU}
    (r : Resources layout ordinary p entered linked initial scope)
    (env : Nat → Option (PeerWrite layout ordinary)) (tick : Nat) :
    ∃ m previous final domain challenge ephemeral before prior,
      Prefix layout ordinary linked env tick entered m previous final initial domain challenge ephemeral before prior := by
  have copies := r.copies
  have hash := r.hash
  have sha := r.sha
  let prefixPeers := peerWindow env tick (entryPrefix linked).length
  let peers := fun copy : CopyEdge => copy.peersAt linked env tick
  obtain ⟨prefixEnd, domainEnd, challengeEnd, ephemeralEnd, beforeNative, domain, challenge, ephemeral, before,
    ranPrefix, domainRun, challengeRun, ephemeralRun, destinationRun, sequence, wroteDomain, wroteChallenge,
    wroteEphemeral, wroteDestination⟩ := copies_from_loader copies.platform copies.view copies.pc copies.mapping
      copies.ordinaryRAM r.signer.caller r.tail.execute copies.stack prefixPeers (peerWindow_length ..) peers copies.copies
  have previous : CopyPrefix layout ordinary entered initial linked peers prefixPeers .destination ephemeralEnd ephemeral :=
    .destination (.ephemeral (.challenge (.start ranPrefix) domainRun) challengeRun) ephemeralRun
  have copied : CopiedPreimage initial domain challenge ephemeral before layout.observed :=
    ⟨sequence, wroteDomain, wroteChallenge, wroteEphemeral, wroteDestination⟩
  obtain ⟨hashedNative, hashed, hashRun⟩ := hash_after_copies env tick copies.platform previous destinationRun copied
    r.signer.caller hash.domainLoaded hash.payload hash.source hash.offSaves hash.offPayload hash.loader.output
    hash.loader hash.copyImage (hash_sha_entry sequence (sha.after_copies previous destinationRun sequence))
  exact ⟨ephemeralEnd,beforeNative,hashedNative,domain,challenge,ephemeral,before,hashed,
    previous,destinationRun,copied,hashRun⟩

end Discv5.IDSign.RISCV64
