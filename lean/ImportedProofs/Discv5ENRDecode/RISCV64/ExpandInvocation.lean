import ImportedProofs.Discv5ENRDecode.RISCV64.ExpandAccess

namespace Discv5.ENRDecode.RISCV64.Expand
open Crypto.Secp256k1 Crypto.Secp256k1.Decompress.RISCV64
open Crypto.RISCV64 (Addr CPU Access)
open Crypto.RISCV64.Linked (Images Loaded Replay)
set_option maxHeartbeats 6500000
set_option maxRecDepth 36000

open Crypto.Baseline (Region)
open Crypto.HMACSHA256 (regionSlice regionSlice_valid regionSlice_inside)

namespace Entry
variable {s : CPU} (h : Entry s)
include h

theorem image_slice (i n : Nat) (aligned : i % 8 = 0) (fit : i + n ≤ 0x2b58) :
    let r := regionSlice (linked s) i n
    ModPow.RISCV64.Readable s.mem r ∧ ∀ p, r.Contains p → (linked s).Contains p := by
  have v := regionSlice_valid _ i n h.imageRead.extent fit
  have w := regionSlice_inside _ i n h.imageRead.extent fit
  have a : (regionSlice (linked s) i n).base.toNat % 8 = 0 := by
    have base := h.imageRead.aligned
    simp only [regionSlice,BitVec.toNat_add,BitVec.toNat_ofNat]
    omega
  exact ⟨⟨v,a,fun p hit => h.imageRead.bytes _ (w p hit)⟩,w⟩

theorem code_valid (r : Image) : (fetchRegion s.pc r).Valid := by
  have fit := (image_fits s.pc r).1
  have h' := regionSlice_valid _ (imageOffset r) (fetchRegion s.pc r).bytes
    h.imageRead.extent (by change _ ≤ 0x2b58; omega)
  unfold fetchRegion
  rw [image_address]
  exact h'


end Entry

set_option linter.unusedSimpArgs false in
theorem CallableEntry.invocation {s : CPU} (c : CallableEntry s) : Invocation s.pc s := by
  have h := c.geometry
  have mod := h.image_slice 0x29c8 104 (by decide) (by decide)
  have exp := h.image_slice 0x2b38 32 (by decide) (by decide)
  have sev := h.image_slice 0x2af8 32 (by decide) (by decide)
  have inv := h.image_slice 0x2b18 32 (by decide) (by decide)
  refine ⟨rfl, (h.executable .main).align, h.room, h.aligned, h.linkEven,
    ⟨h.inputValid, h.keyAligned, h.inputRead⟩,
    ⟨h.outputWrite.extent,h.outputWrite.aligned,h.outputWrite.bytes⟩,
    ⟨h.stackRead.extent,h.stackRead.aligned,h.stackRead.bytes⟩,
    ⟨h.stackWrite.extent,h.stackWrite.aligned,h.stackWrite.bytes⟩,
    ?_,?_,?_,?_,?_,h.stackInput,h.stackOutput,?_,?_,?_,?_,h.outputInput,h.loaded,
    h.executable .main,fun op => h.executable (.lift (.field op)),h.executable (.lift .wrapper),
    ?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,h.executable (.affine .wrapper),
    ?_,?_,?_,?_,?_,?_,?_⟩
  all_goals simp only [modulusTable, sevenTable, exponentTable, affineModulusTable,
    affineExponentTable, LiftX.RISCV64.modulusTable, LiftX.RISCV64.sevenTable,
    LiftX.RISCV64.exponentTable, PointAffine.RISCV64.modulusTable,
    PointAffine.RISCV64.exponentTable, liftBase, affineBase, BitVec.add_assoc]
  · exact mod.1
  · exact exp.1
  · exact sev.1
  · exact fun p m => h.stackImage p ⟨m.1,sev.2 p m.2⟩
  · exact fun p m => h.outputImage p ⟨m.1,sev.2 p m.2⟩
  · exact fun p m => h.stackImage p ⟨m.1,mod.2 p m.2⟩
  · exact fun p m => h.stackImage p ⟨m.1,exp.2 p m.2⟩
  · exact fun p m => h.outputImage p ⟨m.1,mod.2 p m.2⟩
  · exact fun p m => h.outputImage p ⟨m.1,exp.2 p m.2⟩
  · intro r
    cases r
    · exact h.code_valid (.lift .power)
    · exact h.code_valid (.lift (.field .mul))
  · intro r
    cases r
    · exact (h.executable (.lift .power)).align
    · exact (h.executable (.lift (.field .mul))).align
  · intro r
    cases r
    · exact c.fetch (.lift .power)
    · exact c.fetch (.lift (.field .mul))
  · exact c.constants.modulus
  · exact c.constants.inverse
  · exact c.constants.one
  · exact c.constants.r2
  · exact c.constants.seven
  · exact c.constants.exponent
  · exact mod.1
  · exact inv.1
  · exact fun p m => h.stackImage p ⟨m.1,mod.2 p m.2⟩
  · exact fun p m => h.stackImage p ⟨m.1,inv.2 p m.2⟩
  · exact fun p m => h.outputImage p ⟨m.1,mod.2 p m.2⟩
  · exact fun p m => h.outputImage p ⟨m.1,inv.2 p m.2⟩
  · exact fun r => h.code_valid (.affine (.leaf r))
  · exact fun r => (h.executable (.affine (.leaf r))).align
  · exact fun r => c.fetch (.affine (.leaf r))
  · exact c.constants.modulus
  · exact c.constants.inverse
  · exact c.constants.one
  · exact c.inverseExponent

end Discv5.ENRDecode.RISCV64.Expand
