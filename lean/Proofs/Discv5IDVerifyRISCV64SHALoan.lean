import Proofs.Discv5IDVerifyRISCV64HashSafety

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

end Discv5.IDVerify.RISCV64
