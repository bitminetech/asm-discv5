import ImportedProofs.Discv5ReseedX86_64.Child
import Proofs.X86_64.NativeEqual

namespace Discv5.Reseed.X86_64
open X86 Crypto.X86_64 Crypto.Baseline

def privateStack (s : Cpu) : Region := ⟨s.regs.get .rsp - 664#64, 664⟩
def originalReturn (s : Cpu) : Region := ⟨s.regs.get .rsp, 8⟩
def keyRegion (s : Cpu) : Region := ⟨stateKey s, 32⟩
def entropyRegion (s : Cpu) : Region := ⟨s.regs.get .rsi, 32⟩
def wrapperRegion (base : Val) : Region := ⟨base, extent⟩

def scope (base destination : Val) (s : Cpu) : BorrowScope where
  shared p := (wrapperRegion base).Contains p ∨ (imageRegion destination).Contains p ∨
    (originalReturn s).Contains p ∨ (entropyRegion s).Contains p
  exclusive p := (privateStack s).Contains p ∨ (keyRegion s).Contains p

def WrapperLoaded (base : Val) (branch : UInt32) (mem : Mem) : Prop :=
  ∀ i, i < extent → mem.read (base + BitVec.ofNat 64 i) = (image branch)[i]!.toBitVec

structure Entry (base destination : Val) (branch : UInt32) (s : Cpu) (authority : Authority) : Prop where
  live : s.ms = none
  pc : s.rip = base
  linked : CallRelocation base destination branch
  wrapperLoaded : WrapperLoaded base branch s.mem
  childLoaded : Crypto.X86_64.ImageLoaded destination s.mem
  stackBelow : 664 ≤ (s.regs.get .rsp).toNat
  stackAligned : (s.regs.get .rsp).toNat % 16 = 8
  originalReturnValid : (originalReturn s).Valid
  keyValid : (keyRegion s).Valid
  entropyValid : (entropyRegion s).Valid
  imageValid : (imageRegion destination).Valid
  wrapperValid : (wrapperRegion base).Valid
  stackWrapper : (privateStack s).Disjoint (wrapperRegion base)
  stackChild : (privateStack s).Disjoint (imageRegion destination)
  stackKey : (privateStack s).Disjoint (keyRegion s)
  stackEntropy : (privateStack s).Disjoint (entropyRegion s)
  keyWrapper : (keyRegion s).Disjoint (wrapperRegion base)
  keyChild : (keyRegion s).Disjoint (imageRegion destination)
  keyReturn : (keyRegion s).Disjoint (originalReturn s)
  canonical : ∀ p, (scope base destination s).protected p → X86.canonical p = true
  returnCanonical : X86.canonical (s.mem.readSize .q (s.regs.get .rsp)) = true
  readable : ∀ p, (scope base destination s).protected p → authority.readable p
  writable : ∀ p, (scope base destination s).exclusive p → authority.writable p
  executable : ∀ p, (wrapperRegion base).Contains p ∨ (imageRegion destination).Contains p →
    authority.executable p

structure Within (outer inner : Region) : Prop where
  contained : ∀ p, inner.Contains p → outer.Contains p

theorem valid_within (outer inner : Region) (outerValid : outer.Valid)
    (start : outer.base.toNat ≤ inner.base.toNat)
    (finish : inner.base.toNat + inner.bytes ≤ outer.base.toNat + outer.bytes) :
    inner.Valid ∧ Within outer inner := by
  constructor
  · unfold Region.Valid at *
    exact finish.trans outerValid
  · constructor
    intro p inside
    unfold Region.Contains at *
    omega

theorem local_base_nat (s : Cpu) (sp : 664 ≤ (s.regs.get .rsp).toNat) :
    (locals s).toNat = (s.regs.get .rsp).toNat - 152 := by
  unfold locals
  rw [BitVec.toNat_sub_of_le]
  · rfl
  · rw [BitVec.le_def]
    simpa using (show 152 ≤ (s.regs.get .rsp).toNat by omega)

theorem return_base (s : Cpu) : childStack s = s.regs.get .rsp - 160#64 := by
  simp [childStack, locals, BitVec.sub_sub]

theorem own_base_nat (s : Cpu) (sp : 664 ≤ (s.regs.get .rsp).toNat) :
    (privateStack s).base.toNat = (s.regs.get .rsp).toNat - 664 := by
  change (s.regs.get .rsp - 664#64).toNat = _
  rw [BitVec.toNat_sub_of_le]
  · rfl
  · exact sp

theorem child_stack_nat (s : Cpu) (sp : 664 ≤ (s.regs.get .rsp).toNat) :
    (childStack s).toNat = (s.regs.get .rsp).toNat - 160 := by
  rw [return_base, BitVec.toNat_sub_of_le]
  · rfl
  · exact Nat.le_trans (by decide : 160 ≤ 664) sp

end Discv5.Reseed.X86_64

namespace Discv5.Reseed.X86_64
open X86 Crypto.X86_64 Crypto.Baseline
open Crypto.ARM64.Imported (caller_region_contains_offset caller_outside_delta)

structure Geometry (s : Cpu) : Prop where
  privateValid : (privateStack s).Valid
  localValid : (Region.mk (locals s) 152).Valid
  localInside : Within (privateStack s) ⟨locals s, 152⟩
  inputInside : Within (privateStack s) ⟨locals s, 88⟩
  callStackInside : Within (privateStack s) ⟨(privateStack s).base, 512⟩
  returnInside : Within (privateStack s) ⟨childStack s, 8⟩
  callStackInput : (Region.mk (locals s) 88).Disjoint ⟨(privateStack s).base, 512⟩
  inputValid : (Region.mk (locals s) 88).Valid
  callStackValid : (Region.mk (privateStack s).base 512).Valid
  returnValid : (Region.mk (childStack s) 8).Valid

theorem geometry (s : Cpu) (sp : 664 ≤ (s.regs.get .rsp).toNat) : Geometry s := by
  have top := (s.regs.get .rsp).isLt
  have own := own_base_nat s sp
  have localBase := local_base_nat s sp
  have outgoing := child_stack_nat s sp
  have privateValid : (privateStack s).Valid := by
    change (privateStack s).base.toNat + 664 ≤ 2^64
    omega
  have within (b : Val) (n : Nat) (low : (privateStack s).base.toNat ≤ b.toNat)
      (high : b.toNat + n ≤ (s.regs.get .rsp).toNat) :
      (Region.mk b n).Valid ∧ Within (privateStack s) ⟨b, n⟩ := by
    apply valid_within _ _ privateValid low
    change b.toNat + n ≤ (privateStack s).base.toNat + 664
    omega
  have localFrame := within (locals s) 152 (by omega) (by omega)
  have input := within (locals s) 88 (by omega) (by omega)
  have stack := within (privateStack s).base 512 (by omega) (by omega)
  have returnSlot := within (childStack s) 8 (by omega) (by omega)
  refine ⟨privateValid, localFrame.1, localFrame.2, input.2, stack.2, returnSlot.2,
    ?_, input.1, stack.1, returnSlot.1⟩
  intro p ⟨atInput, atStack⟩
  change (locals s).toNat ≤ p.toNat ∧ p.toNat < (locals s).toNat + 88 at atInput
  change (privateStack s).base.toNat ≤ p.toNat ∧ p.toNat < (privateStack s).base.toNat + 512 at atStack
  omega

theorem source_outside (base destination : Val) (branch : UInt32) (s : Cpu)
    (authority : Authority) (entry : Entry base destination branch s authority) : SourceOutside s := by
  have geo := geometry s entry.stackBelow
  intro i hi
  constructor
  · apply caller_outside_delta ⟨locals s, 152⟩ geo.localValid
    intro h
    exact entry.stackKey _ ⟨geo.localInside.contained _ h,
      caller_region_contains_offset (keyRegion s) entry.keyValid i hi⟩
  · apply caller_outside_delta ⟨locals s, 152⟩ geo.localValid
    intro h
    exact entry.stackEntropy _ ⟨geo.localInside.contained _ h,
      caller_region_contains_offset (entropyRegion s) entry.entropyValid i hi⟩

theorem child_mem_outside (base destination : Val) (s : Cpu) (sp : 664 ≤ (s.regs.get .rsp).toNat)
    (p : Val) (outside : ¬ (privateStack s).Contains p) :
    (child base destination s).mem.read p = s.mem.read p := by
  have geo := geometry s sp
  rw [child_readOutsideReturn]
  · apply payload_outside
    apply caller_outside_delta ⟨locals s, 152⟩ geo.localValid
    exact fun inside => outside (geo.localInside.contained _ inside)
  · intro i eq
    apply outside
    rw [eq]
    exact geo.returnInside.contained _ (caller_region_contains_offset _ geo.returnValid _ i.isLt)

end Discv5.Reseed.X86_64
