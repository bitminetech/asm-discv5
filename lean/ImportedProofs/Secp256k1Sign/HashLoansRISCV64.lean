import ImportedProofs.Secp256k1Sign.ThroughHashRISCV64
import Proofs.Discv5IDVerifyRISCV64SHALoan

namespace Discv5.IDSign.RISCV64

open Discv5.IDVerify.RISCV64 (SHAOnlyHashLoans hashCallView hashCallView_permissions hashCallMemory
  hashCallMemory_same_footprint hashCallMemory_eager hashCallMemory_octet)
open LeanRV64D
open Crypto.RISCV64 Crypto.RISCV64.SailPort
open Discv5.Hash.RISCV64 (LinkedImage RawDigestLoans saveLocations wrapperFrame SHAAccess destination loanBefore
  OuterRaw shaFootprint wrapperStack KeepRead KeepWrite retained_exec loan_regs loan_memory
  physicalWritable stackExtent)
open Discv5.Reseed.RISCV64 (TranslatedMemory SamePermission KeepsEager)

structure HashSHAImage (layout : TranslatedMemory) (linked : LinkLayout) (initial : CPU) : Prop where
  loans : let template := hashEntryTemplate initial
    SHAOnlyHashLoans (hashImage linked) (hashCallView layout template template)
  observed : ∀ j < Crypto.RISCV64.image.size,
    layout.observed (destination (hashImage linked) .sha + BitVec.ofNat 64 j)
  offSaves : ∀ j < Crypto.RISCV64.image.size, ∀ i < 104,
    destination (hashImage linked) .sha + BitVec.ofNat 64 j ≠ frameSP initial + BitVec.ofNat 64 i
  offPayload : ∀ j < Crypto.RISCV64.image.size, ∀ i < 155,
    destination (hashImage linked) .sha + BitVec.ofNat 64 j ≠ frameSP initial + 112#64 + BitVec.ofNat 64 i

private theorem hash_sha_rebase {layout : TranslatedMemory} {linked : LinkLayout} {initial child : CPU}
    (loader : HashSHAImage layout linked initial)
    (sp : (hashEntryTemplate initial).reg 2 = child.reg 2)
    (dst : (hashEntryTemplate initial).reg 12 = child.reg 12)
    (selector : (hashEntryTemplate initial).reg 13 = child.reg 13)
    (permissions : SamePermission initial child)
    (eager : KeepsEager initial.mem child.mem)
    (code : ∀ j < Crypto.RISCV64.image.size,
      child.mem.read8 (destination (hashImage linked) .sha + BitVec.ofNat 64 j) =
        initial.mem.read8 (destination (hashImage linked) .sha + BitVec.ofNat 64 j)) :
    SHAOnlyHashLoans (hashImage linked) (hashCallView layout child child) := by
  let template := hashEntryTemplate initial
  have original : SamePermission template child := permissions
  have retained := hashCallView_permissions (outer := layout) (child := child) original
  have narrow : SamePermission (hashCallView layout template template) (hashCallView layout child child) := by
    intro p
    change (hashCallMemory layout template template.mem).perm p = _
    rw [hashCallMemory_same_footprint layout template.mem sp dst selector]
    exact retained p
  refine loader.loans.rebase sp dst narrow (fun a ready => ?_) (fun j hj => ?_)
  · change (hashCallMemory layout template initial.mem).isLazyFree a = false at ready
    change (hashCallMemory layout child child.mem).isLazyFree a = false
    rw [hashCallMemory_eager] at ready ⊢
    exact eager a ready
  · exact (hashCallMemory_octet layout child child.mem _).trans
      ((code j hj).trans (hashCallMemory_octet layout template initial.mem _).symm)

theorem HashSHAImage.after_copies {layout : TranslatedMemory} {ordinary : Addr → Prop}
    {entered ephemeralEnd beforeNative : RegisterMachine} {linked : LinkLayout}
    {initial domain challenge ephemeral before : CPU}
    {peers : ∀ copy, CopyPeers layout ordinary linked copy}
    {prefixPeers : List (Option (Discv5.Reseed.RISCV64.PeerWrite layout ordinary))}
    (loader : HashSHAImage layout linked initial)
    (previous : CopyPrefix layout ordinary entered initial linked peers prefixPeers .destination ephemeralEnd ephemeral)
    (fourth : CopyStage layout ordinary entered initial linked .destination (peers .destination)
      ephemeralEnd beforeNative ephemeral before)
    (sequence : CopySequence initial domain challenge ephemeral before) :
    let child := hashEntry linked (Edge.digest.prepare before)
    SHAOnlyHashLoans (hashImage linked) (hashCallView layout child child) := by
  let child := hashEntry linked (Edge.digest.prepare before)
  have args := hash_arguments_from_copies sequence linked
  have childSP : child.reg 2 = frameSP initial := hash_child_stack sequence
  have childOut : child.reg 12 = frameSP initial + 272#64 := args.2.2.1
  have childSelector : child.reg 13 = 0 := args.2.2.2.1
  have childMem : child.mem = before.mem := args.2.2.2.2
  apply hash_sha_rebase loader
  · refine Eq.trans ?_ childSP.symm
    simp (config := {decide := true}) [hashEntryTemplate, CPU.put, CPU.reg]
  · refine Eq.trans ?_ childOut.symm
    simp (config := {decide := true}) [hashEntryTemplate, CPU.put, CPU.reg]
  · refine Eq.trans ?_ childSelector.symm
    simp (config := {decide := true}) [hashEntryTemplate, CPU.put, CPU.reg]
  · intro p
    rw [childMem]
    exact fourth.after.permissions p
  · rw [childMem]
    exact previous.eager.trans fourth.eager
  · intro j hj
    rw [childMem]
    exact previous.destination_byte fourth _ (loader.observed j hj) (loader.offSaves j hj) (loader.offPayload j hj)

end Discv5.IDSign.RISCV64
