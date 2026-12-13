import ImportedProofs.Secp256k1Verify.RISCV64.PointGeometry
import ImportedProofs.Secp256k1Verify.RISCV64.Borrow

namespace Discv5.Imported.Secp256k1Verify.RISCV64

open Crypto.RISCV64 (CPU Access)
open Crypto.RISCV64.Linked (Replay)
open Crypto.HMACSHA256 (regionSlice regionSlice_inside regionSlice_valid regionSlices_disjoint disjoint_subsets
  frame_base_end)
open Crypto.P256.ModAdd.RISCV64 (readLimbs)
open Discv5.Imported.Secp256k1PointAffine.RISCV64
  (WrapperEntry callStack callOutput callInput callImage fieldRecord exponentRecord Readable.slice
    Writable.slice Readable.replay Writable.replay)

set_option maxRecDepth 18000
set_option maxHeartbeats 8500000

structure AffineValues (out : CPU) : Prop where
  fieldValue : (readLimbs out.mem (fieldRecord out).base).value = Secp256k1PointAffine.prime
  n0Value : (out.mem.read64 ((fieldRecord out).base + 32#64)).toNat = 0xd838091dd2253531
  montOne : (readLimbs out.mem ((fieldRecord out).base + 40#64)).value = 0x1000003d1
  exponentValue : (readLimbs out.mem (exponentRecord out).base).value = Secp256k1PointAffine.inverseExponent
  xReduced : (readLimbs out.mem (callInput out).base).value < Secp256k1PointAffine.prime
  yReduced : (readLimbs out.mem ((callInput out).base + 32#64)).value < Secp256k1PointAffine.prime
  zReduced : (readLimbs out.mem ((callInput out).base + 64#64)).value < Secp256k1PointAffine.prime

theorem CallableEntry.affine_admission {s u out : CPU} {trace : List (List Access)}
    (c : CallableEntry s) (past : Replay (images s.pc) s trace out)
    (sp : u.reg 2 = s.reg 2 - 944#64) (call : CallOperands .normalize s.pc u out)
    (v : AffineValues out) : WrapperEntry out := by
  let h := c.geometry
  have g := point_affine_regions sp call
  have rd := Readable.replay h.stackRead past
  have wr := Writable.replay h.stackWrite past
  have image := Readable.replay h.imageRead past
  have stackFit : 608 + 384 ≤ (stack s).bytes := by change _ ≤ 1936; decide
  have sourceFit : 1376 + 96 ≤ (stack s).bytes := by change _ ≤ 1936; decide
  have targetFit : 1472 + 64 ≤ (stack s).bytes := by change _ ≤ 1936; decide
  have imageFit : 0x1010 + 0x918 ≤ (linked s).bytes := by change _ ≤ 0x1988; decide
  have sourceRegion : callInput out = regionSlice (stack s) 1376 96 := g.source
  have targetRegion : callOutput out = regionSlice (stack s) 1472 64 := g.result
  have stackIn := regionSlice_inside (stack s) 608 384 rd.extent stackFit
  have targetIn := regionSlice_inside (stack s) 1472 64 rd.extent targetFit
  have codeIn := regionSlice_inside (linked s) 0x1010 0x918 image.extent imageFit
  have entryPC : out.pc = s.pc + 0x1010#64 := call.pc
  have imageEq : Secp256k1PointAffine.RISCV64.familyAt out.pc = affineImages s.pc := by
    rw [entryPC]
    rfl
  have exec (i : Secp256k1PointAffine.RISCV64.Image) :
      out.mem.canExec (Secp256k1PointAffine.RISCV64.codeRegion out.pc i).base
        (Secp256k1PointAffine.RISCV64.codeRegion out.pc i).bytes = true := by
    unfold Secp256k1PointAffine.RISCV64.codeRegion
    rw [imageEq, Arm64.Memory.canExec, Crypto.HMACSHA256.RISCV64.allPerm_eq_of_perm past.keeps_permissions]
    exact c.fetch (.affine i)
  have height := call.stack.trans sp
  have room : 944 ≤ (s.reg 2).toNat := by have := h.room; omega
  have available := frame_base_end (s.reg 2) 944 room
  have initialSize := h.room
  have initialAlign := h.aligned
  have pcEven : s.pc.toNat % 2 = 0 := (h.executable .verify).align
  refine {
    image := imageEq ▸ loaded_affine (past.keeps_code h.loaded)
    imageValid := g.image ▸ regionSlice_valid _ _ _ image.extent imageFit
    codeExecutable := exec
    codeAligned := by rw [entryPC, BitVec.toNat_add]; change (s.pc.toNat + 0x1010) % 2^64 % 2 = 0; omega
    stackRead := by rw [g.stack]; exact Readable.slice rd 608 384 (by decide) stackFit
    stackWrite := by rw [g.stack]; exact Writable.slice wr 608 384 (by decide) stackFit
    outputRead := by rw [targetRegion]; exact Readable.slice rd 1472 64 (by decide) targetFit
    outputWrite := by rw [targetRegion]; exact Writable.slice wr 1472 64 (by decide) targetFit
    input := by rw [sourceRegion]; exact Readable.slice rd 1376 96 (by decide) sourceFit
    field := ?_
    exponent := ?_
    stackSize := by rw [height]; omega
    stackAlignment := by rw [height]; omega
    returnAligned := by rw [call.link, BitVec.toNat_add]; change (s.pc.toNat + 0x652) % 2^64 % 2 = 0; omega
    stackPoint := by rw [g.stack, sourceRegion]; exact regionSlices_disjoint _ _ _ _ _ rd.extent (by decide) sourceFit
    stackOutput := by rw [g.stack, targetRegion]; exact regionSlices_disjoint _ _ _ _ _ rd.extent (by decide) targetFit
    stackCode := by rw [g.stack, g.image]; exact disjoint_subsets h.stackImage stackIn codeIn
    outputPoint := by
      rw [targetRegion, sourceRegion]
      intro p hit
      exact regionSlices_disjoint _ _ _ _ _ rd.extent (by decide : 1376 + 96 ≤ 1472) targetFit p hit.symm
    outputCode := by rw [targetRegion, g.image]; exact disjoint_subsets h.stackImage targetIn codeIn
    fieldValue := v.fieldValue
    n0Value := v.n0Value
    montOne := v.montOne
    exponentValue := v.exponentValue
    xReduced := v.xReduced
    yReduced := v.yReduced
    zReduced := v.zReduced
  }
  · have location : fieldRecord out = regionSlice (linked s) 0x17b8 72 := by
      unfold fieldRecord
      rw [g.image]
      unfold regionSlice
      rw [BitVec.add_assoc]
      rfl
    rw [location]
    exact Readable.slice image 0x17b8 72 (by decide) (by decide : 0x17b8 + 72 ≤ 0x1988)
  · have location : exponentRecord out = regionSlice (linked s) 0x1908 32 := by
      unfold exponentRecord
      rw [g.image]
      unfold regionSlice
      rw [BitVec.add_assoc]
      rfl
    rw [location]
    exact Readable.slice image 0x1908 32 (by decide) (by decide : 0x1908 + 32 ≤ 0x1988)

end Discv5.Imported.Secp256k1Verify.RISCV64
