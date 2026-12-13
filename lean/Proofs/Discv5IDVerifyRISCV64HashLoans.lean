import Proofs.Discv5IDVerifyRISCV64ThroughHash

namespace Discv5.IDVerify.RISCV64

open LeanRV64D
open Crypto.RISCV64 Crypto.RISCV64.SailPort
open Discv5.Hash.RISCV64 (LinkedImage RawDigestLoans saveLocations wrapperFrame SHAAccess destination loanBefore
  OuterRaw shaFootprint wrapperStack KeepRead KeepWrite retained_exec loan_regs loan_memory
  physicalWritable stackExtent)
open Discv5.Reseed.RISCV64 (TranslatedMemory SamePermission KeepsEager)

structure SHAOnlyHashLoans (linked : LinkedImage) (s : CPU) : Prop where
  restore : ∀ u ∈ saveLocations, s.mem.canRead (wrapperFrame s + BitVec.ofNat 64 u.2) 8 = true
  access : SHAAccess (destination linked .sha) (loanBefore linked .sha s)
  caller : OuterRaw linked s (shaFootprint (loanBefore linked .sha s))
  disjoint : ∀ j < Crypto.RISCV64.image.size,
    ¬(wrapperStack s).Contains (destination linked .sha + BitVec.ofNat 64 j)

theorem SHAOnlyHashLoans.admit {layout : TranslatedMemory} {ordinary : Addr → Prop} {linked : LinkedImage} {s : CPU}
    {native : RegisterMachine}
    (loans : SHAOnlyHashLoans linked s) (selectSHA : s.reg 13 = 0) :
    RawDigestLoans layout ordinary linked s native :=
  ⟨loans.restore, fun _ => ⟨loans.access, loans.caller, loans.disjoint⟩,
    fun nonSHA => (nonSHA selectSHA).elim⟩

theorem SHAOnlyHashLoans.rebase {linked : LinkedImage} {s t : CPU}
    (loans : SHAOnlyHashLoans linked s)
    (sp : s.reg 2 = t.reg 2) (dst : s.reg 12 = t.reg 12)
    (permissions : SamePermission s t) (eager : KeepsEager s.mem t.mem)
    (loaded : ∀ j < Crypto.RISCV64.image.size,
      t.mem.read8 (destination linked .sha + BitVec.ofNat 64 j) =
        s.mem.read8 (destination linked .sha + BitVec.ofNat 64 j)) :
    SHAOnlyHashLoans linked t := by
  let beforeLoan := loanBefore linked .sha s
  let afterLoan := loanBefore linked .sha t
  have wp : wrapperFrame s = wrapperFrame t := by unfold wrapperFrame; rw [sp]
  have fromArgs := loan_regs linked .sha s
  have toArgs := loan_regs linked .sha t
  have sameSP : beforeLoan.reg 2 = afterLoan.reg 2 := fromArgs.1.trans (wp.trans toArgs.1.symm)
  have sameIn : beforeLoan.reg 10 = afterLoan.reg 10 := fromArgs.2.1.trans ((congrArg (· + 112#64) wp).trans toArgs.2.1.symm)
  have sameOut : beforeLoan.reg 11 = afterLoan.reg 11 := fromArgs.2.2.1.trans (dst.trans toArgs.2.2.1.symm)
  have sameLink : beforeLoan.reg 1 = afterLoan.reg 1 := fromArgs.2.2.2.1.trans toArgs.2.2.2.1.symm
  have rights : SamePermission beforeLoan afterLoan := fun a => permissions a
  have ready : KeepsEager beforeLoan.mem afterLoan.mem := eager
  have mem (j : Nat) (hj : j < Crypto.RISCV64.image.size) :
      afterLoan.mem.read8 (destination linked .sha + BitVec.ofNat 64 j) =
        s.mem.read8 (destination linked .sha + BitVec.ofNat 64 j) := loaded j hj
  have sourceEq : callerInput beforeLoan 328 = callerInput afterLoan 328 := by unfold callerInput; rw [sameIn]
  have destEq : callerOutput beforeLoan = callerOutput afterLoan := by unfold callerOutput; rw [sameOut]
  have stackEq : callerStack beforeLoan = callerStack afterLoan := by unfold callerStack entryStack; rw [sameSP]
  have footprintEq : shaFootprint beforeLoan = shaFootprint afterLoan := by unfold shaFootprint; rw [stackEq, destEq]
  have wrapEq : wrapperStack s = wrapperStack t := by unfold wrapperStack; rw [wp]
  have a : SHAAccess (destination linked .sha) beforeLoan := loans.access
  refine ⟨fun u hu => wp ▸ KeepRead permissions eager _ _ (loans.restore u hu), ?_, ?_, wrapEq ▸ loans.disjoint⟩
  · exact {
      messageAligned := sameIn ▸ a.messageAligned
      digestAligned := sameOut ▸ a.digestAligned
      stackAligned := sameSP ▸ a.stackAligned
      stackAvailable := sameSP ▸ a.stackAvailable
      returnAligned := sameLink ▸ a.returnAligned
      inputValid := sourceEq ▸ a.inputValid
      outputValid := destEq ▸ a.outputValid
      stackValid := stackEq ▸ a.stackValid
      imageValid := a.imageValid
      outputInput := destEq ▸ sourceEq ▸ a.outputInput
      outputStack := destEq ▸ stackEq ▸ a.outputStack
      outputImage := destEq ▸ a.outputImage
      stackInput := stackEq ▸ sourceEq ▸ a.stackInput
      stackImage := stackEq ▸ a.stackImage
      inputRead := fun p hp => KeepRead rights ready p 1 (a.inputRead p (sourceEq ▸ hp))
      stackRead := fun p hp => KeepRead rights ready p 1 (a.stackRead p (stackEq ▸ hp))
      stackWrite := fun p hp => KeepWrite rights p 1 (a.stackWrite p (stackEq ▸ hp))
      outputWrite := fun p hp => KeepWrite rights p 1 (a.outputWrite p (destEq ▸ hp))
      pc := toArgs.2.2.2.2
      loaded := fun j hj => (mem j hj).trans (a.loaded j hj)
      imageAligned := a.imageAligned
      imageRead := KeepRead rights ready _ _ a.imageRead
      textExecute := retained_exec rights _ _ a.textExecute
      imageReadOnly := fun j hj => by rw [← rights]; exact a.imageReadOnly j hj
      fetchTail := retained_exec rights _ _ a.fetchTail }
  · have outer : OuterRaw linked s (shaFootprint beforeLoan) := loans.caller
    exact ⟨footprintEq ▸ outer.codeStack, footprintEq ▸ outer.codeOutput,
      footprintEq ▸ wrapEq ▸ outer.wrapperStackApart, footprintEq ▸ wrapEq ▸ outer.wrapperOutputApart⟩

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

end Discv5.IDVerify.RISCV64
