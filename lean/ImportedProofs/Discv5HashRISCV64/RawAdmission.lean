import ImportedProofs.Discv5HashRISCV64.Run

namespace Discv5.Hash.RISCV64
open LeanRV64D
open Crypto.RISCV64 Crypto.RISCV64.SailPort
open Crypto.Baseline (Region Authority)
open Crypto.ARM64.Imported (allPerm_true_iff caller_region_contains_offset)
open Discv5.Reseed.RISCV64
set_option maxHeartbeats 3500000
set_option maxRecDepth 1000000

theorem KeepRead {before after : CPU}
    (permissions : SamePermission before after) (eager : KeepsEager before.mem after.mem)
    (a : Addr) (n : Nat) (access : before.mem.canRead a n = true) : after.mem.canRead a n = true := by
  apply retained_read permissions a n access
  simp only [Arm64.Memory.canRead,Bool.and_eq_true] at access
  have keepEager (addr : Addr) (width : Nat) (read : before.mem.allNoLazyFree addr width = true) :
      after.mem.allNoLazyFree addr width = true := by
    induction width generalizing addr with
    | zero => rfl
    | succ w ih =>
      simp only [Arm64.Memory.allNoLazyFree,Bool.and_eq_true,Bool.not_eq_true'] at read ⊢
      exact ⟨eager addr read.1,ih _ read.2⟩
  exact keepEager a n access.2

theorem KeepWrite {before after : CPU}
    (permissions : SamePermission before after)
    (a : Addr) (n : Nat) (access : before.mem.canWrite a n = true) : after.mem.canWrite a n = true := by
  apply (allPerm_true_iff _ (fun p => p.w && !p.x) _ _).mpr
  intro i hi
  rw [← permissions]
  exact (allPerm_true_iff _ (fun p => p.w && !p.x) _ _).mp access i hi

def loanBefore (linked : LinkedImage) (kind : Target) (initial : CPU) : CPU :=
  { (((initial.put 2 (wrapperFrame initial)).put 10 (wrapperFrame initial + 112#64)).put 11 (initial.reg 12)).put
      1 (resumePC linked kind) with pc := destination linked kind }

theorem loan_regs (linked : LinkedImage) (kind : Target) (initial : CPU) :
    (loanBefore linked kind initial).reg 2 = wrapperFrame initial ∧
    (loanBefore linked kind initial).reg 10 = wrapperFrame initial + 112#64 ∧
    (loanBefore linked kind initial).reg 11 = initial.reg 12 ∧
    (loanBefore linked kind initial).reg 1 = resumePC linked kind ∧
    (loanBefore linked kind initial).pc = destination linked kind := by
  change ((((initial.put 2 _).put 10 _).put 11 _).put 1 _).reg 2 = _ ∧
    ((((initial.put 2 _).put 10 _).put 11 _).put 1 _).reg 10 = _ ∧
    ((((initial.put 2 _).put 10 _).put 11 _).put 1 _).reg 11 = _ ∧
    ((((initial.put 2 _).put 10 _).put 11 _).put 1 _).reg 1 = _ ∧
    destination linked kind = destination linked kind
  simp (config := {decide := true}) only [reg_put,if_true,if_false, and_self]

theorem loan_memory (linked : LinkedImage) (kind : Target) (initial : CPU) :
    (loanBefore linked kind initial).mem = initial.mem := rfl

theorem loan_registers_agree {linked : LinkedImage} {initial child : CPU}
    (ready : DigestReady linked initial child) :
    let base := loanBefore linked (digestKind (initial.reg 13)) initial
    child.reg 2 = base.reg 2 ∧ child.reg 10 = base.reg 10 ∧ child.reg 11 = base.reg 11 ∧
      child.reg 1 = base.reg 1 ∧ child.pc = base.pc := by
  obtain ⟨stack,input,output,link,pc⟩ := loan_regs linked (digestKind (initial.reg 13)) initial
  exact ⟨ready.stack.trans stack.symm,ready.input.trans input.symm,ready.output.trans output.symm,
    ready.link.trans link.symm,ready.pc.trans pc.symm⟩

theorem sha_loan {linked : LinkedImage} {initial child : CPU}
    (selected : initial.reg 13 = 0)
    (ready : DigestReady linked initial child)
    (access : SHAAccess (destination linked .sha) (loanBefore linked .sha initial))
    (outside : ∀ j < Crypto.RISCV64.image.size,
      ¬(wrapperStack initial).Contains (destination linked .sha + BitVec.ofNat 64 j)) :
    SHAAccess (destination linked .sha) child := by
  have branch : digestKind (initial.reg 13) = .sha := if_pos selected
  have regs := loan_registers_agree ready
  rw [branch] at regs
  obtain ⟨sp,input,output,link,pc⟩ := regs
  let loan := loanBefore linked .sha initial
  have same : SamePermission loan child := fun a => by
    rw [loan_memory]
    exact ready.permissions a
  have eager : KeepsEager loan.mem child.mem := by rw [loan_memory]; exact ready.eager
  have inRegion : callerInput child 328 = callerInput loan 328 := by simp only [callerInput,input,loan]
  have outRegion : callerOutput child = callerOutput loan := by simp only [callerOutput,output,loan]
  have stackRegion : callerStack child = callerStack loan := by simp only [callerStack,entryStack,sp,loan]
  refine
    { messageAligned := by rw [input]; exact access.messageAligned
      digestAligned := by rw [output]; exact access.digestAligned
      stackAligned := by rw [sp]; exact access.stackAligned
      stackAvailable := by rw [sp]; exact access.stackAvailable
      returnAligned := by rw [link]; exact access.returnAligned
      inputValid := by rw [inRegion]; exact access.inputValid
      outputValid := by rw [outRegion]; exact access.outputValid
      stackValid := by rw [stackRegion]; exact access.stackValid
      imageValid := access.imageValid
      outputInput := by rw [inRegion,outRegion]; exact access.outputInput
      outputStack := by rw [outRegion,stackRegion]; exact access.outputStack
      outputImage := by rw [outRegion]; exact access.outputImage
      stackInput := by rw [inRegion,stackRegion]; exact access.stackInput
      stackImage := by rw [stackRegion]; exact access.stackImage
      inputRead := fun p known => KeepRead same eager p 1 (access.inputRead p (inRegion ▸ known))
      stackRead := fun p known => KeepRead same eager p 1 (access.stackRead p (stackRegion ▸ known))
      stackWrite := fun p known => KeepWrite same p 1 (access.stackWrite p (stackRegion ▸ known))
      outputWrite := fun p known => KeepWrite same p 1 (access.outputWrite p (outRegion ▸ known))
      pc := pc.trans access.pc
      loaded := ?_
      imageAligned := access.imageAligned
      imageRead := KeepRead same eager _ _ access.imageRead
      textExecute := retained_exec same _ _ access.textExecute
      imageReadOnly := ?_
      fetchTail := retained_exec same _ _ access.fetchTail }
  · intro j hj
    exact (ready.frame _ (outside j hj)).trans (access.loaded j hj)
  · intro j hj
    rw [← same]
    exact access.imageReadOnly j hj

end Discv5.Hash.RISCV64

namespace Discv5.Hash.RISCV64
open LeanRV64D
open Crypto.RISCV64 Crypto.RISCV64.SailPort
open Crypto.Baseline (Region Authority)
open Discv5.Reseed.RISCV64
open Crypto.Keccak256 (byteLength)
open Crypto.Keccak256.RISCV64 (callMemory frameBase codeBytes instructions loaded)
set_option maxHeartbeats 4500000
set_option maxRecDepth 1000000

theorem keccak_table_address (base : Addr) (i : Nat) (j : Nat) :
    Crypto.Keccak256.wordAddress (base + 0x560#64) i + BitVec.ofNat 64 j =
      base + BitVec.ofNat 64 (0x560 + (8 * i + j)) := by
  simp only [Crypto.Keccak256.wordAddress,BitVec.ofNat_add,BitVec.add_assoc]

theorem keccak_loan {linked : LinkedImage} {initial child : CPU} {authority : Authority}
    (selected : initial.reg 13 ≠ 0) (ready : DigestReady linked initial child)
    (access : KeccakAccess (destination linked .keccak) initial (loanBefore linked .keccak initial) authority)
    (outside : ∀ j < 0x620,
      ¬(wrapperStack initial).Contains (destination linked .keccak + BitVec.ofNat 64 j)) :
    KeccakAccess (destination linked .keccak) initial child authority := by
  have branch : digestKind (initial.reg 13) = .keccak := if_neg selected
  have regs := loan_registers_agree ready
  rw [branch] at regs
  obtain ⟨sp,input,output,link,pc⟩ := regs
  let loan := loanBefore linked .keccak initial
  have spK : child.reg 2#5 = loan.reg 2#5 := sp
  have inputK : child.reg 10#5 = loan.reg 10#5 := input
  have outputK : child.reg 11#5 = loan.reg 11#5 := output
  have linkK : child.reg 1#5 = loan.reg 1#5 := link
  have memory : callMemory (destination linked .keccak) child 328 =
      callMemory (destination linked .keccak) loan 328 := by
    simp only [callMemory,frameBase,spK,inputK,outputK]
  refine
    { memory := memory.symm ▸ access.memory
      executable := access.executable
      codeAligned := access.codeAligned
      code := ?_
      constants := ?_
      stackAligned := by rw [frameBase,spK]; exact access.stackAligned
      stackCapacity := by rw [spK]; exact access.stackCapacity
      pc := pc.trans access.pc
      linkAligned := by rw [linkK]; exact access.linkAligned }
  · intro j within
    have n : byteLength instructions < 0x620 := by decide +kernel
    change UInt8.ofBitVec (child.mem.read8 _) = _
    rw [ready.frame _ (outside j (by omega))]
    exact access.code j within
  · intro i
    rw [← access.constants i]
    apply read64_of_bytes
    intro j
    rw [loan_memory,keccak_table_address]
    have count : i.val < 24 := i.isLt
    have count' := j.isLt
    exact ready.frame _ (outside _ (by omega))

end Discv5.Hash.RISCV64

namespace Discv5.Hash.RISCV64
open LeanRV64D
open Crypto.RISCV64 Crypto.RISCV64.SailPort
open Crypto.Baseline (Region Authority)
open Crypto.ARM64.Imported (caller_region_contains_offset)
open Discv5.Reseed.RISCV64
open Discv5.RISCV64.LinuxRAM (RAMFrame)
set_option maxHeartbeats 2600000
set_option maxRecDepth 1000000

def wrapperText (linked : LinkedImage) : Region := ⟨wrappedAddress linked,(image linked).length⟩

theorem wrapper_text_valid (linked : LinkedImage) : (wrapperText linked).Valid := by
  cases linked <;> unfold wrapperText Region.Valid <;> decide +kernel

structure OuterRaw (linked : LinkedImage) (initial : CPU) (footprint : ChildFootprint) : Prop where
  codeStack : (wrapperText linked).Disjoint footprint.stack
  codeOutput : (wrapperText linked).Disjoint footprint.output
  wrapperStackApart : (wrapperStack initial).Disjoint footprint.stack
  wrapperOutputApart : (wrapperStack initial).Disjoint footprint.output

theorem slots_in_wrapper {initial : CPU} (geometry : PrefixGeometry initial)
    {u : Reg × Nat} (included : u ∈ saveLocations) {j : Nat} (byte : j < 8) :
    (wrapperStack initial).Contains (wrapperFrame initial + BitVec.ofNat 64 u.2 + BitVec.ofNat 64 j) := by
  rw [BitVec.add_assoc,← BitVec.ofNat_add]
  apply caller_region_contains_offset (wrapperStack initial) (wrapper_stack_valid geometry)
  have bound : ∀ x ∈ saveLocations, x.2 + 8 ≤ 448 := by decide +kernel
  have enough := bound u included
  change u.2 + j < 448
  omega

theorem OuterRaw.to_live {linked : LinkedImage} {initial child : CPU} {footprint : ChildFootprint}
    (raw : OuterRaw linked initial footprint) (geometry : PrefixGeometry initial)
    (ready : DigestReady linked initial child)
    (slotAccess : ∀ u ∈ saveLocations, initial.mem.canRead (wrapperFrame initial + BitVec.ofNat 64 u.2) 8 = true) :
    OuterLive linked initial child footprint := by
  refine ⟨ready.code,?_,ready.slots,
    fun u live => KeepRead ready.permissions ready.eager _ _ (slotAccess u live),?_⟩
  · intro j within
    have covered := caller_region_contains_offset (wrapperText linked) (wrapper_text_valid linked) j within
    exact ⟨fun h => raw.codeStack _ ⟨covered,h⟩, fun h => raw.codeOutput _ ⟨covered,h⟩⟩
  · intro u present j within
    have slot := slots_in_wrapper geometry present within
    exact ⟨fun h => raw.wrapperStackApart _ ⟨slot,h⟩, fun h => raw.wrapperOutputApart _ ⟨slot,h⟩⟩

def keccakFootprintFor (base : Addr) (cpu : CPU) : ChildFootprint :=
  let extents := Crypto.Keccak256.RISCV64.callMemory base cpu 328
  ⟨extents.frame,extents.digest⟩

theorem sha_footprint_matches {linked : LinkedImage} {initial child : CPU}
    (selected : initial.reg 13 = 0) (ready : DigestReady linked initial child) :
    shaFootprint child = shaFootprint (loanBefore linked .sha initial) := by
  have agree := loan_registers_agree ready
  rw [show digestKind (initial.reg 13) = .sha from if_pos selected] at agree
  simp only [shaFootprint,callerStack,entryStack,callerOutput,agree.1,agree.2.2.1]

theorem keccak_footprint_matches {linked : LinkedImage} {initial child : CPU}
    (selected : initial.reg 13 ≠ 0) (ready : DigestReady linked initial child) :
    keccakFootprintFor (destination linked .keccak) child =
      keccakFootprintFor (destination linked .keccak) (loanBefore linked .keccak initial) := by
  have agree := loan_registers_agree ready
  rw [show digestKind (initial.reg 13) = .keccak from if_neg selected] at agree
  have sp : child.reg 2#5 = (loanBefore linked .keccak initial).reg 2#5 := agree.1
  have out : child.reg 11#5 = (loanBefore linked .keccak initial).reg 11#5 := agree.2.2.1
  simp only [keccakFootprintFor,Crypto.Keccak256.RISCV64.callMemory,Crypto.Keccak256.RISCV64.frameBase,sp,out]

/-- The Keccak platform loan uses the inherited system registers and
metadata at the digest call, with permissions masked by the callee scope. -/
structure RawDigestLoans (layout : TranslatedMemory) (ordinary : Addr → Prop)
    (linked : LinkedImage) (initial : CPU) (hashNativeEntry : RegisterMachine) : Prop where
  slotAccess : ∀ u ∈ saveLocations, initial.mem.canRead (wrapperFrame initial + BitVec.ofNat 64 u.2) 8 = true
  sha : initial.reg 13 = 0 →
    SHAAccess (destination linked .sha) (loanBefore linked .sha initial) ∧
    OuterRaw linked initial (shaFootprint (loanBefore linked .sha initial)) ∧
    ∀ j < Crypto.RISCV64.image.size,
      ¬(wrapperStack initial).Contains (destination linked .sha + BitVec.ofNat 64 j)
  keccak : initial.reg 13 ≠ 0 →
    ∃ authority, KeccakAccess (destination linked .keccak) initial (loanBefore linked .keccak initial) authority ∧
      OuterRaw linked initial (keccakFootprintFor (destination linked .keccak) (loanBefore linked .keccak initial)) ∧
      (∀ j < 0x620, ¬(wrapperStack initial).Contains (destination linked .keccak + BitVec.ofNat 64 j)) ∧
      ∀ child native, ∀ ready : DigestReady linked initial child,
        VirtualState layout native child →
        SystemRegistersAgree hashNativeEntry native → RAMFrame ordinary hashNativeEntry native →
        ∀ actual : KeccakAccess (destination linked .keccak) initial child authority,
          PeerPlatform layout ordinary native (actual.caller ready.message).view

theorem RawDigestLoans.admit {layout : TranslatedMemory} {ordinary : Addr → Prop}
    {linked : LinkedImage} {initial : CPU} {hashNativeEntry : RegisterMachine}
    (raw : RawDigestLoans layout ordinary linked initial hashNativeEntry)
    (geometry : PrefixGeometry initial) : DigestLoans layout ordinary linked initial hashNativeEntry where
  sha selected child ready := by
    obtain ⟨loan,outer,imageApart⟩ := raw.sha selected
    exact ⟨sha_loan selected ready loan imageApart,
      ((sha_footprint_matches selected ready).symm ▸ outer).to_live geometry ready raw.slotAccess⟩
  keccak selected child native ready view sys frame := by
    obtain ⟨authority,loan,outer,imageApart,physical⟩ := raw.keccak selected
    let access := keccak_loan selected ready loan imageApart
    have atChild : OuterRaw linked initial (keccakFootprintFor (destination linked .keccak) child) :=
      (keccak_footprint_matches selected ready).symm ▸ outer
    have live := atChild.to_live geometry ready raw.slotAccess
    exact ⟨authority,access,physical child native ready view sys frame access,live⟩

end Discv5.Hash.RISCV64
