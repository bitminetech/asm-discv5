import ImportedProofs.Secp256k1Verify.X86_64.PointGrants
import ImportedProofs.Secp256k1PointAffine.X86_64.PowerAdmission

namespace Discv5.Imported.Secp256k1Verify.X86_64

open X86
open Crypto.Baseline (Authority Region)
open Crypto.X86_64 (Event)
open Crypto.X86_64.Linked (LinkedReplay CodeAuthority)
open Crypto.HMACSHA256 (regionSlice regionSlice_valid regionSlice_inside regionSlices_disjoint disjoint_subsets)
open Crypto.ARM64.Imported (caller_region_contains_offset)
open Discv5.Imported.Secp256k1PointAffine.X86_64
  (restrictAuthority restricted_code Readable.slice Writable.slice)
open Discv5.Imported.Secp256k1PointAdd.X86_64
  (Invocation ValueAt pointAt b3 scopeAt imageBytes imageAddress)

set_option maxRecDepth 18000
set_option maxHeartbeats 10000000


structure PointAddValues (base : Val) (out : Cpu) : Prop where
  modulusValue : ValueAt out.mem (Secp256k1PointAdd.X86_64.modulus base).base = Secp256k1PointDouble.prime
  inverseValue : out.mem.readSize .q ((Secp256k1PointAdd.X86_64.modulus base).base + 32#64) = 0xd838091dd2253531
  b3Value : ValueAt out.mem (b3 base).base = 0x1500005025
  xReduced : ∀ i : Secp256k1PointAdd.X86_64.Input, ValueAt out.mem (Secp256k1PointAdd.X86_64.source out i).base < Secp256k1PointDouble.prime
  yReduced : ∀ i : Secp256k1PointAdd.X86_64.Input, ValueAt out.mem ((Secp256k1PointAdd.X86_64.source out i).base + 32#64) < Secp256k1PointDouble.prime
  zReduced : ∀ i : Secp256k1PointAdd.X86_64.Input, ValueAt out.mem ((Secp256k1PointAdd.X86_64.source out i).base + 64#64) < Secp256k1PointDouble.prime
  point : ∀ i : Secp256k1PointAdd.X86_64.Input, Secp256k1PointDouble.Valid (pointAt out.mem (Secp256k1PointAdd.X86_64.source out i).base)

private theorem sum_starts_after (i : Secp256k1PointAdd.X86_64.Image) :
    0x3c6 < sumOffset i := by
  cases i with
  | wrapper => decide +kernel
  | child op => cases op <;> decide +kernel

private theorem sum_code_nonempty (s : Cpu) (i : Secp256k1PointAdd.X86_64.Image) :
    0 < (sumImage (sumBase s) i).bytes := by
  change 0 < (sumImage 0 i).bytes
  cases i with
  | wrapper => decide +kernel
  | child op => cases op <;> decide +kernel

theorem Entry.point_add_admission {s out : Cpu} {a : Authority} {pre : List Event} (h : Entry s a)
    (past : LinkedReplay (fullFamily s.rip) a s pre out) (g : PointAddRegions s out)
    (pc : out.rip = sumBase s) (live : out.ms = none)
    (sp : out.regs.get .rsp = s.regs.get .rsp - 896#64)
    (lr : out.mem.readSize .q (out.regs.get .rsp) = s.rip + 0x3c6#64)
    (imageAligned : s.rip.toNat % 8 = 0) (v : PointAddValues (sumBase s) out) :
    ∃ inv : Invocation (sumBase s),
      inv.cpu = out ∧ inv.authority = restrictAuthority (scopeAt (sumBase s) out) a := by
  let localScope := scopeAt (sumBase s) out
  have targetFit : 1304 + 96 ≤ (stack s).bytes := by change _ ≤ 1808; decide
  have sourceFit (i : Secp256k1PointAdd.X86_64.Input) : 1112 + i.offset + 96 ≤ (stack s).bytes := by
    change _ ≤ 1808
    cases i <;> decide
  have stackFit : 352 + 560 ≤ (stack s).bytes := by change _ ≤ 1808; decide
  have linkFit : 912 + 8 ≤ (stack s).bytes := by change _ ≤ 1808; decide
  have modFit : 0x17c8 + 40 ≤ (linked s).bytes := by change _ ≤ 0x1998; decide
  have b3Fit : 0x18d8 + 32 ≤ (linked s).bytes := by change _ ≤ 0x1998; decide
  have modRegion : Secp256k1PointAdd.X86_64.modulus (sumBase s) = regionSlice (linked s) 0x17c8 40 := by
    unfold Secp256k1PointAdd.X86_64.modulus sumBase regionSlice linked
    rw [BitVec.add_assoc]
    rfl
  have b3Region : b3 (sumBase s) = regionSlice (linked s) 0x18d8 32 := by
    unfold b3 sumBase regionSlice linked
    rw [BitVec.add_assoc]
    rfl
  have sourceRegion (i : Secp256k1PointAdd.X86_64.Input) :
      Secp256k1PointAdd.X86_64.source out i = regionSlice (stack s) (1112 + i.offset) 96 := by
    rw [g.source]
    unfold pointSlot
    congr 1
    omega
  have targetRegion : Secp256k1PointAdd.X86_64.destination out = regionSlice (stack s) 1304 96 := g.result
  let rd := h.stackRead
  let wr := h.stackWrite
  have uPoint (i : Secp256k1PointAdd.X86_64.Input) :
      Crypto.P256.ModPow.X86_64.Readable (Secp256k1PointAdd.X86_64.source out i) a := by
    rw [sourceRegion]; exact Readable.slice rd _ _ (sourceFit i)
  have uWork : Crypto.P256.ModPow.X86_64.Readable (Secp256k1PointAdd.X86_64.stack out) a := by
    rw [g.stack]; exact Readable.slice rd _ _ stackFit
  have wWork : Crypto.P256.ModPow.X86_64.Writable (Secp256k1PointAdd.X86_64.stack out) a := by
    rw [g.stack]; exact Writable.slice wr _ _ stackFit
  have wTarget : Crypto.P256.ModPow.X86_64.Writable (Secp256k1PointAdd.X86_64.destination out) a := by
    rw [targetRegion]; exact Writable.slice wr _ _ targetFit
  have uLink : Crypto.P256.ModPow.X86_64.Readable (Secp256k1PointAdd.X86_64.link out) a := by
    rw [g.link]; exact Readable.slice rd _ _ linkFit
  have uMod : Crypto.P256.ModPow.X86_64.Readable (Secp256k1PointAdd.X86_64.modulus (sumBase s)) a := by
    rw [modRegion]; exact Readable.slice h.image _ _ modFit
  have uB3 : Crypto.P256.ModPow.X86_64.Readable (b3 (sumBase s)) a := by
    rw [b3Region]; exact Readable.slice h.image _ _ b3Fit
  have workIn : ∀ p, (Secp256k1PointAdd.X86_64.stack out).Contains p → (stack s).Contains p := by
    rw [g.stack]; exact regionSlice_inside _ _ _ rd.extent stackFit
  have targetIn : ∀ p, (Secp256k1PointAdd.X86_64.destination out).Contains p → (stack s).Contains p := by
    rw [targetRegion]; exact regionSlice_inside _ _ _ rd.extent targetFit
  have modIn : ∀ p, (Secp256k1PointAdd.X86_64.modulus (sumBase s)).Contains p → (linked s).Contains p := by
    rw [modRegion]; exact regionSlice_inside _ _ _ h.image.extent modFit
  have b3In : ∀ p, (b3 (sumBase s)).Contains p → (linked s).Contains p := by
    rw [b3Region]; exact regionSlice_inside _ _ _ h.image.extent b3Fit
  have codeValid (i : Secp256k1PointAdd.X86_64.Image) : (sumImage (sumBase s) i).Valid := by
    rw [sum_image_window]; exact regionSlice_valid _ _ _ h.image.extent (sum_image_fit s i)
  have codeIn (i : Secp256k1PointAdd.X86_64.Image) :
      ∀ p, (sumImage (sumBase s) i).Contains p → (linked s).Contains p := by
    rw [sum_image_window]; exact regionSlice_inside _ _ _ h.image.extent (sum_image_fit s i)
  have returnOutside (i : Secp256k1PointAdd.X86_64.Image) :
      ¬ (sumImage (sumBase s) i).Contains (out.mem.readSize .q (Secp256k1PointAdd.X86_64.link out).base) := by
    change ¬ (sumImage (sumBase s) i).Contains (out.mem.readSize .q (out.regs.get .rsp))
    rw [lr, sum_image_window]
    exact h.return_before_window (sum_starts_after i)
      (sum_image_fit s i) (sum_code_nonempty s i)
  have cfgAligned (offset : Nat) (aligned : offset % 8 = 0) :
      (s.rip + BitVec.ofNat 64 offset).toNat % 8 = 0 := by
    rw [BitVec.toNat_add, BitVec.toNat_ofNat]
    omega
  have sourceBorrow (i : Secp256k1PointAdd.X86_64.Input) (p : Val)
      (hit : (Secp256k1PointAdd.X86_64.source out i).Contains p) : localScope.protected p := by
    classical
    by_cases target : (Secp256k1PointAdd.X86_64.destination out).Contains p
    · exact .inr (.inr target)
    · exact .inl (.inr (.inr (.inr (.inr ⟨⟨i,hit⟩, target⟩))))
  let inv : Invocation (sumBase s) := {
    cpu := out
    authority := restrictAuthority localScope a
    pc := pc
    live := live
    image := fun i => past.keeps_code (h.executable (.add i)) (h.code (.add i))
    codeValid := codeValid
    code := fun i => restricted_code (h.executable (.add i)) fun j fit =>
      .inl (.inl ⟨i, caller_region_contains_offset _ (codeValid i) j fit⟩)
    continuationCanonical := by
      change canonical (out.mem.readSize .q (out.regs.get .rsp)) = true
      rw [lr]
      exact h.near _ (by decide : 0x3c6 < 0x1998)
    continuationOutside := returnOutside
    stackValid := uWork.extent
    linkValid := uLink.extent
    sourceValid := fun i => (uPoint i).extent
    destinationValid := wTarget.extent
    modulusValid := uMod.extent
    b3Valid := uB3.extent
    aligned := h.called_height sp
    sourceAligned := fun i => by rw [g.source]; exact h.point_slot_aligned _ _ (by cases i <;> decide)
    destinationAligned := by rw [g.result]; exact h.point_slot_aligned _ _ (by decide)
    modulusAligned := by rw [modRegion]; exact cfgAligned 0x17c8 (by decide)
    b3Aligned := by rw [b3Region]; exact cfgAligned 0x18d8 (by decide)
    compatible := fun i => .inr (by
      rw [sourceRegion, targetRegion]
      exact regionSlices_disjoint _ _ _ _ _ rd.extent (by cases i <;> decide) targetFit)
    stackInput := fun i => by
      rw [g.stack, sourceRegion]
      exact regionSlices_disjoint _ _ _ _ _ rd.extent (by omega) (sourceFit i)
    stackOutput := by
      rw [g.stack, targetRegion]
      exact regionSlices_disjoint _ _ _ _ _ rd.extent (by decide) targetFit
    stackLink := by rw [g.stack, g.link]; exact regionSlices_disjoint _ _ _ _ _ rd.extent (by decide) linkFit
    stackCode := fun i => disjoint_subsets h.stackCode workIn (codeIn i)
    stackModulus := disjoint_subsets h.stackCode workIn modIn
    stackB3 := disjoint_subsets h.stackCode workIn b3In
    outputLink := by
      rw [targetRegion, g.link]
      intro p hit
      exact regionSlices_disjoint _ _ _ _ _ rd.extent (by decide : 912 + 8 ≤ 1304) targetFit p hit.symm
    outputCode := fun i => disjoint_subsets h.stackCode targetIn (codeIn i)
    outputModulus := disjoint_subsets h.stackCode targetIn modIn
    outputB3 := disjoint_subsets h.stackCode targetIn b3In
    inputRead := fun i p hit => ⟨((uPoint i).read p hit).1, ((uPoint i).read p hit).2, sourceBorrow i p hit⟩
    stackRead := fun p hit => ⟨(uWork.read p hit).1, (uWork.read p hit).2, .inr (.inl hit)⟩
    stackWrite := fun p hit => ⟨(wWork.write p hit).1, (wWork.write p hit).2, .inl hit⟩
    linkRead := fun p hit => ⟨(uLink.read p hit).1, (uLink.read p hit).2, .inl (.inr (.inl hit))⟩
    outputWrite := fun p hit => ⟨(wTarget.write p hit).1, (wTarget.write p hit).2, .inr hit⟩
    modulusRead := fun p hit => ⟨(uMod.read p hit).1, (uMod.read p hit).2, .inl (.inr (.inr (.inl hit)))⟩
    b3Read := fun p hit => ⟨(uB3.read p hit).1, (uB3.read p hit).2, .inl (.inr (.inr (.inr (.inl hit))))⟩
    modulusValue := v.modulusValue
    inverseValue := v.inverseValue
    b3Value := v.b3Value
    xReduced := v.xReduced
    yReduced := v.yReduced
    zReduced := v.zReduced
    point := v.point
    permissions := ⟨fun _ p => p.2, fun _ p => p.2, fun _ p => p.2⟩
  }
  exact ⟨inv, rfl, rfl⟩

end Discv5.Imported.Secp256k1Verify.X86_64
