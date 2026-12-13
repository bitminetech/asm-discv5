import ImportedProofs.Secp256k1LiftX.X86_64.Invocation

namespace Discv5.Imported.Secp256k1LiftX.X86_64

open X86
open Crypto.Baseline (Authority Region)
open Crypto.HMACSHA256 (regionSlice stackRegion_slice regionSlice_inside regionSlices_disjoint
  disjoint_subsets regionSlice_valid frame_base_end)
open Crypto.P256.ModPow.X86_64 (stack destination input exponentInput constants)

attribute [local irreducible] CallSite.enter

theorem candidate_layout {s t : Cpu} (ctx : BodyContext s t)
    (pc : t.rip = s.rip + 0xdf#64) (c : Called .candidate s.rip t (CallSite.candidate.enter t)) :
    stack (CallSite.candidate.enter t) = regionSlice (stackReserve s) 0 176 ∧
    Crypto.P256.ModPow.X86_64.returnSlot (CallSite.candidate.enter t) = regionSlice (stackReserve s) 176 8 ∧
    destination (CallSite.candidate.enter t) = regionSlice (stackReserve s) 248 32 ∧
    input (CallSite.candidate.enter t) = regionSlice (stackReserve s) 216 32 ∧
    exponentInput (CallSite.candidate.enter t) = exponentRegion s ∧
    constants (CallSite.candidate.enter t) = regionSlice (linkedImage s) 0x1358 72 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · unfold stack stackReserve
    rw [c.stack, ctx.stack, stackRegion_slice _ _ _ _ (by decide)]
    simp [Crypto.HMACSHA256.stackRegion, BitVec.sub_sub]
  · unfold Crypto.P256.ModPow.X86_64.returnSlot stackReserve
    rw [c.stack, ctx.stack, stackRegion_slice _ _ _ _ (by decide), BitVec.sub_sub]
    rfl
  · unfold destination stackReserve
    rw [c.destination, stackRegion_slice _ _ _ _ (by decide)]
    change (⟨t.regs.get .rsp + 64#64, 32⟩ : Region) = _
    rw [ctx.stack]
    congr 1
    bv_omega
  · unfold input stackReserve
    rw [c.left, stackRegion_slice _ _ _ _ (by decide)]
    change (⟨t.regs.get .rsp + 32#64, 32⟩ : Region) = _
    rw [ctx.stack]
    congr 1
    bv_omega
  · unfold exponentInput exponentRegion
    rw [c.right]
    change (⟨t.rip + 0x13e9#64, 32⟩ : Region) = _
    rw [pc, BitVec.add_assoc]
    rfl
  · unfold constants
    rw [c.modulus, ctx.table]
    rfl

theorem candidate_room {s t : Cpu} {a : Authority} (h : Invocation s a)
    (ctx : BodyContext s t) (c : Called .candidate s.rip t (CallSite.candidate.enter t)) :
    176 ≤ ((CallSite.candidate.enter t : Cpu).regs.get .rsp).toNat ∧
      ((CallSite.candidate.enter t : Cpu).regs.get .rsp).toNat % 16 = 8 := by
  have low : 256 ≤ (s.regs.get .rsp).toNat := by have := h.room; omega
  have nw := frame_base_end (s.regs.get .rsp) 256 low
  have size := h.room
  have align := h.aligned
  rw [c.stack, ctx.stack, BitVec.sub_sub]
  change 176 ≤ (s.regs.get .rsp - 256#64).toNat ∧ (s.regs.get .rsp - 256#64).toNat % 16 = 8
  omega

end Discv5.Imported.Secp256k1LiftX.X86_64
