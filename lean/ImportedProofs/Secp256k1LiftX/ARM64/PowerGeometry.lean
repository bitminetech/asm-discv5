import ImportedProofs.Secp256k1LiftX.ARM64.PowerValue
import ImportedProofs.Secp256k1LiftX.ARM64.Admission

namespace Discv5.Imported.Secp256k1LiftX.ARM64

open Arm64 (State)
open Crypto.ARM64.Imported
open Crypto.Baseline (Region BorrowScope)
open Crypto.HMACSHA256 (stackRegion regionSlice regionSlice_inside)
open Crypto.P256.ModPow.ARM64 (stack destination leftInput constants publicInput wrapperCode multiplierCode)
open Discv5.MessageDecrypt.ARM64 (ChildBorrow)

def linkedRegion (base : Word) : Region := ⟨base, exponentOffset + 32⟩

def wrapperScope (s : State) : BorrowScope where
  shared p := (linkedRegion s.pc).Contains p ∨ (inputRegion s).Contains p
  exclusive p := (frameRegion s).Contains p ∨ (⟨s.readReg64 .x0, 96⟩ : Region).Contains p

structure PowerGeometry (incoming entry : State) : Prop where
  work : stack entry = regionSlice (frameRegion incoming) 0 160
  result : destination entry = regionSlice (frameRegion incoming) 224 32
  radicand : leftInput entry = regionSlice (frameRegion incoming) 192 32
  modulus : constants entry = regionSlice (linkedRegion incoming.pc) modulusOffset 72
  exponent : publicInput entry = regionSlice (linkedRegion incoming.pc) exponentOffset 32
  code : wrapperCode (powAddress incoming.pc) = regionSlice (linkedRegion incoming.pc) powOffset 216
  mul : multiplierCode (powAddress incoming.pc) = regionSlice (linkedRegion incoming.pc) mulOffset 872

theorem power_geometry {incoming before : State}
    (pc : before.pc = incoming.pc + BitVec.ofNat 64 (Call.squareRoot.offset - 16))
    (sp : before.sp = incoming.sp - 288#64)
    (modulus : before.readReg64 .x28 = incoming.pc + BitVec.ofNat 64 modulusOffset) :
    PowerGeometry incoming (Call.squareRoot.enteredState before) := by
  have entry := Call.squareRoot.entered before incoming.pc pc
  constructor
  · unfold stack regionSlice frameRegion stackRegion
    rw [entry.stack, sp, BitVec.sub_sub, BitVec.add_zero]
    rfl
  · unfold destination regionSlice frameRegion stackRegion
    rw [entry.x0, Call.arguments, sp]
    congr 1
    bv_omega
  · unfold leftInput regionSlice frameRegion stackRegion
    rw [entry.x1, Call.arguments, sp]
    congr 1
    bv_omega
  · unfold constants regionSlice linkedRegion
    rw [entry.x3, modulus]
  · unfold publicInput regionSlice linkedRegion
    rw [entry.x2, Call.arguments, pc, BitVec.add_assoc]
    rfl
  · rfl
  · unfold multiplierCode
    rw [mul_address]
    rfl

theorem PowerGeometry.loans {incoming entry : State} (g : PowerGeometry incoming entry)
    (frame : (frameRegion incoming).Valid)
    (code : (linkedRegion incoming.pc).Valid) :
    ChildBorrow (wrapperScope incoming) (Child.pow.scope incoming.pc entry) := by
  have stackInside (p : Word) (hit : (stack entry).Contains p) :
      (frameRegion incoming).Contains p :=
    regionSlice_inside _ 0 160 frame (by change 0 + 160 ≤ 448; decide) p (g.work ▸ hit)
  have resultInside (p : Word) (hit : (destination entry).Contains p) :
      (frameRegion incoming).Contains p :=
    regionSlice_inside _ 224 32 frame (by change 224 + 32 ≤ 448; decide) p (g.result ▸ hit)
  have owned (p : Word)
      (hit : (stack entry).Contains p ∨ (destination entry).Contains p) :
      (wrapperScope incoming).exclusive p :=
    .inl (hit.elim (stackInside p) (resultInside p))
  refine ⟨?_, owned⟩
  intro p hit
  rcases hit with read | write
  · rcases read with wrapper | leaf | operand
    · exact .inl (.inl (regionSlice_inside _ _ 216 code
        (by change powOffset + 216 ≤ exponentOffset + 32; decide) p (g.code ▸ wrapper)))
    · exact .inl (.inl (regionSlice_inside _ _ 872 code
        (by change mulOffset + 872 ≤ exponentOffset + 32; decide) p (g.mul ▸ leaf)))
    · rcases operand.1 with radicand | exponent | modulus
      · exact .inr (.inl (regionSlice_inside _ 192 32 frame
          (by change 192 + 32 ≤ 448; decide) p (g.radicand ▸ radicand)))
      · exact .inl (.inl (regionSlice_inside _ _ 32 code
          (by change exponentOffset + 32 ≤ exponentOffset + 32; decide) p (g.exponent ▸ exponent)))
      · exact .inl (.inl (regionSlice_inside _ _ 72 code
          (by change modulusOffset + 72 ≤ exponentOffset + 32; decide) p (g.modulus ▸ modulus)))
  · exact .inr (owned p write)

end Discv5.Imported.Secp256k1LiftX.ARM64
