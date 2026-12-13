import ImportedProofs.Secp256k1Verify.X86_64.CallSiteReplay
import ImportedProofs.Secp256k1LiftX.X86_64.FieldGeometry

namespace Discv5.Imported.Secp256k1Verify.X86_64

open X86
open Crypto.Baseline (Authority Region)
open Crypto.HMACSHA256 (regionSlice stackRegion_slice regionSlice_inside regionSlices_disjoint disjoint_subsets)
open Crypto.HMACSHA256.X86_64 (savedBase)
open Crypto.P256.ModMul.X86_64 (scratchRegion resultRegion leftRegion rightRegion tableRegion linkRegion)
open Crypto.P256.ModPow.X86_64 (Readable Writable)
open Crypto.P256.PointLoad.X86_64 (MulFootprints)
open Discv5.Imported.Secp256k1LiftX.X86_64 (FieldWindows)
open Discv5.Imported.Secp256k1PointAffine.X86_64 (Readable.slice Writable.slice)

set_option maxRecDepth 18000
set_option maxHeartbeats 10000000

private def localRegion (s : Cpu) (off : Nat) : Region := regionSlice (stack s) (920 + off) 32
private def orderTable (s : Cpu) : Region := regionSlice (linked s) 0x1830 40

structure MulRegions (site : Site) (s out : Cpu) : Prop where
  frame : Crypto.P256.ModMul.X86_64.stackRegion out = regionSlice (stack s) 864 56
  scratch : scratchRegion out = regionSlice (stack s) 864 48
  link : linkRegion out = regionSlice (stack s) 912 8
  table : tableRegion out = orderTable s
  result : resultRegion out = localRegion s site.destination
  left : leftRegion out = localRegion s site.operand
  right : rightRegion out = localRegion s site.other

theorem Site.mul_regions {s u : Cpu} (site : Site) (mul : site.child = .mul)
    (startSP : u.regs.get .rsp = s.regs.get .rsp - 888#64)
    (orderPtr : u.regs.get .r15 = s.rip + 0x1830#64)
    (ready : Prepared site s.rip u (site.preparedState u))
    (regs : (site.calledState u).regs = (site.preparedState u).regs.set .rsp (u.regs.get .rsp - 8#64)) :
    MulRegions site s (site.calledState u) := by
  have sp : (site.calledState u).regs.get .rsp = s.regs.get .rsp - 896#64 := by
    rw [regs, Regs.get_set_same, startSP, BitVec.sub_sub]
    rfl
  have ptr (r : GPR) (other : .rsp ≠ r) :
      (site.calledState u).regs.get r = (site.preparedState u).regs.get r := by
    rw [regs, Regs.get_set_ne _ _ _ _ other]
  have sameBase (off : Nat) : (s.regs.get .rsp - 888#64) + BitVec.ofNat 64 off =
      (s.regs.get .rsp - 1808#64) + BitVec.ofNat 64 (920 + off) := by
    rw [BitVec.ofNat_add, ← BitVec.add_assoc]
    congr 1
    bv_omega
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · unfold Crypto.P256.ModMul.X86_64.stackRegion savedBase stack
    rw [sp, BitVec.sub_sub, stackRegion_slice _ _ _ _ (by decide)]
    rfl
  · unfold scratchRegion savedBase stack
    rw [sp, BitVec.sub_sub, stackRegion_slice _ _ _ _ (by decide)]
    rfl
  · unfold linkRegion stack
    rw [sp, stackRegion_slice _ _ _ _ (by decide)]
  · unfold tableRegion orderTable linked regionSlice
    rw [ptr .rcx (by decide), ready.modulus, mul, orderPtr]
  · unfold resultRegion localRegion stack regionSlice Crypto.HMACSHA256.stackRegion
    rw [ptr .rdi (by decide), ready.destination, startSP]
    rw [sameBase]
  · unfold leftRegion localRegion stack regionSlice Crypto.HMACSHA256.stackRegion
    rw [ptr .rsi (by decide), ready.first, startSP]
    rw [sameBase]
  · unfold rightRegion localRegion stack regionSlice Crypto.HMACSHA256.stackRegion
    rw [ptr .rdx (by decide), ready.second, mul, startSP]
    rw [sameBase]

theorem Entry.mul_windows {s out : Cpu} {a : Authority} (h : Entry s a) (site : Site)
    (mul : site.child = .mul) (regions : MulRegions site s out) : FieldWindows a out := by
  have r (off : Nat) (fits : 920 + off + 32 ≤ 1808) : Readable (localRegion s off) a :=
    Readable.slice h.stackRead _ _ fits
  have w (off : Nat) (fits : 920 + off + 32 ≤ 1808) : Writable (localRegion s off) a :=
    Writable.slice h.stackWrite _ _ fits
  have dst : 920 + site.destination + 32 ≤ 1808 := by cases site <;> decide
  have lhs : 920 + site.operand + 32 ≤ 1808 := by cases site <;> decide
  have rhs : 920 + site.other + 32 ≤ 1808 := by cases site <;> decide
  refine ⟨regions.left.symm ▸ r _ lhs, regions.right.symm ▸ r _ rhs, ?_,
    regions.result.symm ▸ r _ dst, regions.result.symm ▸ w _ dst, ?_, ?_, ?_⟩
  · rw [regions.table]
    exact Readable.slice h.image 0x1830 40 (by decide : 0x1830 + 40 ≤ 0x1998)
  · rw [regions.scratch]
    exact Readable.slice h.stackRead 864 48 (by decide : 864 + 48 ≤ 1808)
  · rw [regions.scratch]
    exact Writable.slice h.stackWrite 864 48 (by decide : 864 + 48 ≤ 1808)
  · rw [regions.link]
    exact Readable.slice h.stackRead 912 8 (by decide : 912 + 8 ≤ 1808)

theorem Entry.mul_footprints {s out : Cpu} {a : Authority} (h : Entry s a) (site : Site)
    (mul : site.child = .mul) (regions : MulRegions site s out) : MulFootprints out := by
  have w := h.mul_windows site mul regions
  have frameFit : 864 + 56 ≤ (stack s).bytes := by change _ ≤ 1808; decide
  have scratchFit : 864 + 48 ≤ (stack s).bytes := by change _ ≤ 1808; decide
  have frameValid := Crypto.HMACSHA256.regionSlice_valid (stack s) _ _ h.stackRead.extent frameFit
  have separate (n off : Nat) (apart : 864 + n ≤ 920 + off) (fits : 920 + off + 32 ≤ 1808) :
      (regionSlice (stack s) 864 n).Disjoint (localRegion s off) :=
    regionSlices_disjoint _ _ _ _ _ h.stackRead.extent apart fits
  refine ⟨regions.frame.symm ▸ frameValid, w.scratchRead.extent, w.resultRead.extent, w.left.extent,
    w.right.extent, w.table.extent, ?_, ?_, ?_, ?_⟩
  · rw [regions.frame, regions.result]
    exact separate 56 _ (by omega) (by cases site <;> decide)
  · rw [regions.scratch, regions.left]
    exact separate 48 _ (by omega) (by cases site <;> decide)
  · rw [regions.scratch, regions.right]
    exact separate 48 _ (by omega) (by cases site <;> decide)
  · rw [regions.scratch, regions.table]
    exact disjoint_subsets h.stackCode
      (regionSlice_inside _ _ _ h.stackRead.extent scratchFit)
      (regionSlice_inside _ _ _ h.image.extent (by change 0x1830 + 40 ≤ 0x1998; decide))

end Discv5.Imported.Secp256k1Verify.X86_64
