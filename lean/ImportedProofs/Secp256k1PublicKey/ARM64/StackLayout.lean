import ImportedProofs.Secp256k1PublicKey.ARM64.PrepareEntry

namespace Discv5.Imported.Secp256k1PublicKey.ARM64

open Arm64 (State)
open Crypto.Baseline (Region)
open Crypto.HMACSHA256 (stackRegion stackRegion_valid regionSlice regionSlice_valid regionSlice_inside
  regionSlices_disjoint stackRegion_slice)

def completeStack (initial : State) : Region := stackRegion initial.sp 1312

theorem childStackSlice (initial : State) {sub : Nat} (fit : sub ≤ 928) :
    stackRegion (initial.sp - 384#64) sub = regionSlice (completeStack initial) (928 - sub) sub := by
  unfold completeStack
  rw [stackRegion_slice _ _ _ _ (by omega)]
  unfold stackRegion
  congr 1
  rw [show 1312 - (928 - sub) = 384 + sub by omega, BitVec.ofNat_add, ← BitVec.sub_sub]

theorem localFrameSlice (initial : State) :
    localFrame initial = regionSlice (completeStack initial) 928 384 := by
  unfold completeStack localFrame
  rw [stackRegion_slice _ _ _ _ (by decide)]
  rfl

theorem localSlice (initial : State) {offset size : Nat} (fit : offset + size ≤ 384) :
    (⟨initial.sp - 384#64 + BitVec.ofNat 64 offset, size⟩ : Region) =
      regionSlice (completeStack initial) (928 + offset) size := by
  unfold completeStack
  rw [stackRegion_slice _ _ _ _ (by omega)]
  congr 1
  rw [show 1312 - (928 + offset) = 384 - offset by omega]
  have h : 384 = 384 - offset + offset := by omega
  nth_rw 1 [show (384#64 : Addr) = BitVec.ofNat 64 (384 - offset + offset) by rw [← h]]
  rw [BitVec.ofNat_add, ← BitVec.sub_sub, BitVec.sub_add_cancel]

theorem preservedSpillsSlice (initial : State) :
    spills initial = regionSlice (completeStack initial) 1216 96 := by
  unfold completeStack spills
  rw [stackRegion_slice _ _ _ _ (by decide)]
  rfl

theorem childLinkUsesStack {initial site : State} (stack : site.sp = initial.sp - 384#64) :
    (s : Nat) → s ≤ 928 → stackRegion site.sp s = regionSlice (completeStack initial) (928 - s) s := by
  intro bytes bound
  rw [stack]
  exact childStackSlice initial bound

theorem localSlotContains {initial : State} (available : 1312 ≤ initial.sp.toNat)
    {offset size : Nat} (fit : offset + size ≤ 384) (p : Addr) :
    (⟨initial.sp - 384#64 + BitVec.ofNat 64 offset, size⟩ : Region).Contains p →
      (completeStack initial).Contains p := by
  rw [localSlice initial fit]
  exact regionSlice_inside _ _ _ (stackRegion_valid _ _ available) (by
    change 928 + offset + size ≤ 1312
    omega) p

theorem childLocalApart {initial : State} (available : 1312 ≤ initial.sp.toNat)
    {sub offset size : Nat} (childFit : sub ≤ 928) (fit : offset + size ≤ 384) :
    (stackRegion (initial.sp - 384#64) sub).Disjoint
      ⟨initial.sp - 384#64 + BitVec.ofNat 64 offset, size⟩ := by
  rw [childStackSlice initial childFit, localSlice initial fit]
  exact regionSlices_disjoint _ _ _ _ _ (stackRegion_valid _ _ available) (by omega)
    (by change 928 + offset + size ≤ 1312; omega)

end Discv5.Imported.Secp256k1PublicKey.ARM64
