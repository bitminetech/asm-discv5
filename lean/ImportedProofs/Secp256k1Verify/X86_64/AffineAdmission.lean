import ImportedProofs.Secp256k1Verify.X86_64.PointGeometry
import ImportedProofs.Secp256k1Verify.X86_64.FlagReplay

namespace Discv5.Imported.Secp256k1Verify.X86_64

open X86
open Crypto.Baseline (Authority)
open Crypto.X86_64 (Event)
open Crypto.X86_64.Linked (LinkedReplay CodeAuthority)
open Crypto.X86_64.FieldReplay (loaded)
open Crypto.HMACSHA256 (regionSlice regionSlice_inside regionSlice_valid regionSlices_disjoint disjoint_subsets
  frame_base_end)
open Crypto.P256.ModMul.X86_64 (readLimbs)
open Discv5.Imported.Secp256k1PointAffine.X86_64
  (WrapperEntry callStack callOutput callInput callImage callReturn fieldRecord exponentRecord
    Readable.slice Writable.slice)

set_option maxRecDepth 18000
set_option maxHeartbeats 8500000

structure AffineValues (out : Cpu) : Prop where
  fieldValue : (readLimbs out.mem (fieldRecord out).base).value = Secp256k1PointAffine.prime
  n0Value : (out.mem.readSize .q ((fieldRecord out).base + 32#64)).toNat = 0xd838091dd2253531
  montOne : (readLimbs out.mem ((fieldRecord out).base + 40#64)).value = 0x1000003d1
  exponentValue : (readLimbs out.mem (exponentRecord out).base).value = Secp256k1PointAffine.inverseExponent
  xReduced : (readLimbs out.mem (callInput out).base).value < Secp256k1PointAffine.prime
  yReduced : (readLimbs out.mem ((callInput out).base + 32#64)).value < Secp256k1PointAffine.prime
  zReduced : (readLimbs out.mem ((callInput out).base + 64#64)).value < Secp256k1PointAffine.prime

theorem Entry.affine_admission {s out : Cpu} {a : Authority} {pre : List Event} (h : Entry s a)
    (past : LinkedReplay (fullFamily s.rip) a s pre out) (g : PointAffineRegions s out)
    (pc : out.rip = s.rip + 0x11a0#64) (sp : out.regs.get .rsp = s.regs.get .rsp - 896#64)
    (lr : out.mem.readSize .q (out.regs.get .rsp) = s.rip + 0x3db#64)
    (live : out.ms = none) (v : AffineValues out) : WrapperEntry out a := by
  have stackFit : 608 + 304 ≤ (stack s).bytes := by change _ ≤ 1808; decide
  have sourceFit : 1304 + 96 ≤ (stack s).bytes := by change _ ≤ 1808; decide
  have targetFit : 1400 + 64 ≤ (stack s).bytes := by change _ ≤ 1808; decide
  have imageFit : 0x11a0 + 0x798 ≤ (linked s).bytes := by change _ ≤ 0x1998; decide
  have sourceRegion : callInput out = regionSlice (stack s) 1304 96 := g.source
  have targetRegion : callOutput out = regionSlice (stack s) 1400 64 := g.result
  have stackIn := regionSlice_inside (stack s) 608 304 h.stackRead.extent stackFit
  have targetIn := regionSlice_inside (stack s) 1400 64 h.stackRead.extent targetFit
  have codeIn := regionSlice_inside (linked s) 0x11a0 0x798 h.image.extent imageFit
  let child := Secp256k1PointAffine.X86_64.familyAt out.rip
  have good (i : Secp256k1PointAffine.X86_64.Image) : CodeAuthority (child.bytes i) (child.address i) a := by
    unfold child
    rw [pc]
    exact h.executable (.affine i)
  have loadedChild (i : Secp256k1PointAffine.X86_64.Image) : loaded (child.bytes i) (child.address i) out := by
    unfold child
    rw [pc]
    exact past.keeps_code (h.executable (.affine i)) (h.code (.affine i))
  have initialSize := h.room
  have initialAlign := h.alignment
  have room : 896 ≤ (s.regs.get .rsp).toNat := by omega
  have available := frame_base_end (s.regs.get .rsp) 896 room
  refine {
    live := live
    wrapper := loadedChild .wrapper
    power := loadedChild .exponentiate
    multiplier := loadedChild .multiply
    wrapperCode := good .wrapper
    powerCode := good .exponentiate
    multiplierCode := good .multiply
    imageValid := g.image ▸ regionSlice_valid _ _ _ h.image.extent imageFit
    stackRead := by rw [g.stack]; exact Readable.slice h.stackRead 608 304 stackFit
    stackWrite := by rw [g.stack]; exact Writable.slice h.stackWrite 608 304 stackFit
    link := by rw [g.link]; exact Readable.slice h.stackRead 912 8 (by decide : 912 + 8 ≤ 1808)
    outputRead := by rw [targetRegion]; exact Readable.slice h.stackRead 1400 64 targetFit
    outputWrite := by rw [targetRegion]; exact Writable.slice h.stackWrite 1400 64 targetFit
    input := by rw [sourceRegion]; exact Readable.slice h.stackRead 1304 96 sourceFit
    field := ?_
    exponent := ?_
    stackSize := by rw [sp]; omega
    stackAlignment := by rw [sp]; omega
    linkCanonical := by rw [lr]; exact h.near _ (by decide : 0x3db < 0x1998)
    stackPoint := by rw [g.stack, sourceRegion]; exact regionSlices_disjoint _ _ _ _ _ h.stackRead.extent (by decide) sourceFit
    stackOutput := by rw [g.stack, targetRegion]; exact regionSlices_disjoint _ _ _ _ _ h.stackRead.extent (by decide) targetFit
    stackCode := by rw [g.stack, g.image]; exact disjoint_subsets h.stackCode stackIn codeIn
    outputPoint := by
      rw [targetRegion, sourceRegion]
      intro p hit
      exact regionSlices_disjoint _ _ _ _ _ h.stackRead.extent (by decide : 1304 + 96 ≤ 1400) targetFit p hit.symm
    outputCode := by rw [targetRegion, g.image]; exact disjoint_subsets h.stackCode targetIn codeIn
    linkOutput := by rw [g.link, targetRegion]; exact regionSlices_disjoint _ _ _ _ _ h.stackRead.extent (by decide) targetFit
    fieldValue := v.fieldValue
    n0Value := v.n0Value
    montOne := v.montOne
    exponentValue := v.exponentValue
    xReduced := v.xReduced
    yReduced := v.yReduced
    zReduced := v.zReduced
  }
  · have location : fieldRecord out = regionSlice (linked s) 0x17c8 72 := by
      unfold fieldRecord
      rw [g.image]
      unfold regionSlice
      rw [BitVec.add_assoc]
      rfl
    rw [location]
    exact Readable.slice h.image 0x17c8 72 (by decide : 0x17c8 + 72 ≤ 0x1998)
  · have location : exponentRecord out = regionSlice (linked s) 0x1918 32 := by
      unfold exponentRecord
      rw [g.image]
      unfold regionSlice
      rw [BitVec.add_assoc]
      rfl
    rw [location]
    exact Readable.slice h.image 0x1918 32 (by decide : 0x1918 + 32 ≤ 0x1998)

end Discv5.Imported.Secp256k1Verify.X86_64
