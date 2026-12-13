import ImportedProofs.Secp256k1Verify.RISCV64.CallSiteReplay
import ImportedProofs.Secp256k1LiftX.RISCV64.FieldAdmission

namespace Discv5.Imported.Secp256k1Verify.RISCV64

open Crypto.RISCV64 (CPU Access)
open Crypto.RISCV64.Linked (Replay)
open Crypto.Baseline (Region)
open Crypto.HMACSHA256 (regionSlice stackRegion_slice regionSlice_inside regionSlices_disjoint disjoint_subsets)
open Crypto.P256.ModMul.RISCV64 (Footprints savedStack resultRegion leftRegion rightRegion constantRegion)
open Crypto.P256.ModPow.RISCV64 (Readable Writable)
open Crypto.P256.ModMul (Modulus)
open Crypto.P256.PointLoad.RISCV64 (fieldRead)
open Discv5.Imported.Secp256k1LiftX.RISCV64 (FieldResources)
open Discv5.Imported.Secp256k1PointAffine.RISCV64 (Readable.slice Writable.slice Readable.replay Writable.replay)

set_option maxRecDepth 18000
set_option maxHeartbeats 8000000

private def localRegion (s : CPU) (off : Nat) : Region := regionSlice (stack s) (992 + off) 32
private def orderTable (s : CPU) : Region := regionSlice (linked s) 0x1820 40

structure MulRegions (site : Site) (s out : CPU) : Prop where
  frame : Crypto.P256.ModMul.RISCV64.stackRegion out = regionSlice (stack s) 960 32
  table : constantRegion out = orderTable s
  result : resultRegion out = localRegion s site.destination
  left : leftRegion out = localRegion s site.operand
  right : rightRegion out = localRegion s site.other

theorem Site.mul_regions {s u out : CPU} (site : Site) (mul : site.child = .mul)
    (startSP : u.reg 2 = s.reg 2 - 944#64) (orderPtr : u.reg 25 = s.pc + 0x1820#64)
    (called : CallOperands site s.pc u out) : MulRegions site s out := by
  have sp : out.reg 2 = s.reg 2 - 944#64 := called.stack.trans startSP
  have sameBase (off : Nat) : (s.reg 2 - 944#64) + BitVec.ofNat 64 off =
      (s.reg 2 - 1936#64) + BitVec.ofNat 64 (992 + off) := by
    rw [BitVec.ofNat_add, ← BitVec.add_assoc]
    congr 1
    bv_omega
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · unfold Crypto.P256.ModMul.RISCV64.stackRegion savedStack stack
    rw [sp, BitVec.sub_sub, stackRegion_slice _ _ _ _ (by decide)]
    rfl
  · unfold constantRegion orderTable linked regionSlice
    rw [called.modulus, mul, orderPtr]
  · unfold resultRegion localRegion stack regionSlice Crypto.HMACSHA256.stackRegion
    rw [called.destination, startSP]
    rw [sameBase]
  · unfold leftRegion localRegion stack regionSlice Crypto.HMACSHA256.stackRegion
    rw [called.first, startSP]
    rw [sameBase]
  · unfold rightRegion localRegion stack regionSlice Crypto.HMACSHA256.stackRegion
    rw [called.second, mul, startSP]
    rw [sameBase]

theorem Entry.mul_resources {s out : CPU} {pre : List (List Access)} (h : Entry s)
    (site : Site) (path : Replay (images s.pc) s pre out) (regions : MulRegions site s out)
    (left : (fieldRead out 11).value < (fieldRead out 13).value)
    (right : (fieldRead out 12).value < (fieldRead out 13).value)
    (even : (out.reg 1).toNat % 2 = 0)
    (mont : Modulus (fieldRead out 13).value (out.mem.read64 (out.reg 13 + 32#64)).toNat) :
    FieldResources .mul out := by
  have stackRead := Readable.replay h.stackRead path
  have stackWrite := Writable.replay h.stackWrite path
  have image := Readable.replay h.imageRead path
  have r (off : Nat) (aligned : off % 8 = 0) (fits : 992 + off + 32 ≤ 1936) : Readable out.mem (localRegion s off) :=
    Readable.slice stackRead _ _ (by omega) fits
  have w (off : Nat) (aligned : off % 8 = 0) (fits : 992 + off + 32 ≤ 1936) : Writable out.mem (localRegion s off) :=
    Writable.slice stackWrite _ _ (by omega) fits
  have dst : Writable out.mem (resultRegion out) := regions.result.symm ▸ w _ (by cases site <;> decide) (by cases site <;> decide)
  have lhs : Readable out.mem (leftRegion out) := regions.left.symm ▸ r _ (by cases site <;> decide) (by cases site <;> decide)
  have rhs : Readable out.mem (rightRegion out) := regions.right.symm ▸ r _ (by cases site <;> decide) (by cases site <;> decide)
  have config : Readable out.mem (constantRegion out) := by
    rw [regions.table]
    exact Readable.slice image 0x1820 40 (by decide) (by decide : 0x1820 + 40 ≤ 0x1988)
  refine ⟨lhs, rhs, config, dst, left, right, even, fun _ => ?_⟩
  have frameFit : 960 + 32 ≤ (stack s).bytes := by change _ ≤ 1936; decide
  have rd : Readable out.mem (Crypto.P256.ModMul.RISCV64.stackRegion out) := by
    rw [regions.frame]
    exact Readable.slice stackRead 960 32 (by decide) frameFit
  have wr : Writable out.mem (Crypto.P256.ModMul.RISCV64.stackRegion out) := by
    rw [regions.frame]
    exact Writable.slice stackWrite 960 32 (by decide) frameFit
  have disjoint (off : Nat) (fits : 992 + off + 32 ≤ 1936) :
      (regionSlice (stack s) 960 32).Disjoint (localRegion s off) :=
    regionSlices_disjoint _ _ _ _ _ h.stackRead.extent (by omega) fits
  refine ⟨rd, wr, ⟨rd.extent, dst.extent, lhs.extent, rhs.extent, config.extent, ?_, ?_, ?_, ?_⟩, mont⟩
  · rw [regions.frame, regions.result]
    exact disjoint _ (by cases site <;> decide)
  · rw [regions.frame, regions.left]
    exact disjoint _ (by cases site <;> decide)
  · rw [regions.frame, regions.right]
    exact disjoint _ (by cases site <;> decide)
  · rw [regions.frame, regions.table]
    exact disjoint_subsets h.stackImage
      (regionSlice_inside _ _ _ h.stackRead.extent frameFit)
      (regionSlice_inside _ _ _ h.imageRead.extent (by change 0x1820 + 40 ≤ 0x1988; decide))

end Discv5.Imported.Secp256k1Verify.RISCV64
