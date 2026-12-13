import ImportedProofs.Secp256k1PointAffine.ARM64.WrapperEntry

namespace Discv5.Imported.Secp256k1PointAffine.ARM64

open Crypto.ARM64.Imported
open Crypto.Baseline (Region)
open Crypto.HMACSHA256 (stackRegion regionSlice regionSlice_valid regionSlice_inside stackRegion_slice
  regionSlices_disjoint disjoint_subsets)
open Crypto.P256.ModPow.ARM64 (stack destination leftInput constants publicInput wrapperCode multiplierCode)
open Discv5.MessageDecrypt.ARM64 (ChildBorrow)

structure PowerGeometry (s t : Arm64.State) : Prop where
  stack : stack t = regionSlice (callStack s) 0 160
  output : destination t = regionSlice (callStack s) 160 32
  input : leftInput t = regionSlice (callInput s) 64 32
  table : constants t = fieldRecord s
  exponent : publicInput t = exponentRecord s
  wrapper : wrapperCode (powBase s.pc) = regionSlice (callImage s) exponentiateOffset 216
  child : multiplierCode (powBase s.pc) = regionSlice (callImage s) multiplyOffset 872

attribute [local irreducible] entryState powerEntry

theorem WrapperEntry.powerGeometry {s : Arm64.State} (h : WrapperEntry s) :
    PowerGeometry s (powerEntry s) := by
  have regs := power_registers s h.entryGrants
  constructor
  · unfold Crypto.P256.ModPow.ARM64.stack callStack
    rw [regs.stack, stackRegion_slice _ _ _ _ (by decide)]
    unfold localStack stackRegion
    change (⟨(s.sp - 160#64) - 160#64, 160⟩ : Region) = ⟨s.sp - 320#64, 160⟩
    rw [BitVec.sub_sub]
    rfl
  · unfold destination callStack
    rw [regs.result, stackRegion_slice _ _ _ _ (by decide)]
    rfl
  · unfold leftInput callInput regionSlice
    rw [regs.pointZ]
  · unfold constants fieldRecord callImage regionSlice
    rw [regs.modulus]
  · unfold publicInput exponentRecord callImage regionSlice
    rw [regs.exponent]
  · rfl
  · change (⟨Crypto.P256.ModPow.ARM64.multiplyBase (powBase s.pc), 872⟩ : Region) = _
    rw [multiply_base]
    rfl

theorem WrapperEntry.loans {s : Arm64.State} (h : WrapperEntry s) :
    ChildBorrow (scope s) (Crypto.P256.ModPow.ARM64.scopeAt (powBase s.pc) (powerEntry s)) := by
  have g := h.powerGeometry
  have stackInside (p : Word) (hit : (Crypto.P256.ModPow.ARM64.stack (powerEntry s)).Contains p) : (callStack s).Contains p :=
    regionSlice_inside _ 0 160 h.stack.toReadable.valid (by change _ ≤ 320; decide) p (g.stack ▸ hit)
  have outInside (p : Word) (hit : (destination (powerEntry s)).Contains p) : (callStack s).Contains p :=
    regionSlice_inside _ 160 32 h.stack.toReadable.valid (by change _ ≤ 320; decide) p (g.output ▸ hit)
  have owned (p : Word) (hit : (Crypto.P256.ModPow.ARM64.stack (powerEntry s)).Contains p ∨ (destination (powerEntry s)).Contains p) :
      (scope s).exclusive p := by
    rcases hit with stackHit | outputHit
    · exact .inl (stackInside p stackHit)
    · exact .inl (outInside p outputHit)
  refine ⟨?_, owned⟩
  intro p hit
  rcases hit with shared | exclusive
  · rcases shared with wrapper | child | operand
    · exact .inl (.inr (regionSlice_inside _ _ 216 h.codeValid (by change _ ≤ 0x738; decide) p (g.wrapper ▸ wrapper)))
    · exact .inl (.inr (regionSlice_inside _ _ 872 h.codeValid (by change _ ≤ 0x738; decide) p (g.child ▸ child)))
    · rcases operand.1 with input | exponent | table
      · exact .inl (.inl (regionSlice_inside _ 64 32 h.point.valid (by change _ ≤ 96; decide) p (g.input ▸ input)))
      · exact .inl (.inr (regionSlice_inside _ _ 32 h.codeValid (by change _ ≤ 0x738; decide) p (g.exponent ▸ exponent)))
      · exact .inl (.inr (regionSlice_inside _ _ 72 h.codeValid (by change _ ≤ 0x738; decide) p (g.table ▸ table)))
  · exact .inr (owned p exclusive)

end Discv5.Imported.Secp256k1PointAffine.ARM64
