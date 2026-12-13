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
open Discv5.Imported.Secp256k1PointMul.X86_64
  (Invocation ValueAt Reduced pointAt scalar b3 scopeAt imageBytes imageAddress)

set_option maxRecDepth 18000
set_option maxHeartbeats 10000000


structure ScalarPointValues (base : Val) (out : Cpu) : Prop where
  modulusValue : ValueAt out.mem (Secp256k1PointMul.X86_64.modulus base).base = Secp256k1PointDouble.prime
  inverseValue : out.mem.readSize .q ((Secp256k1PointMul.X86_64.modulus base).base + 32#64) = 0xd838091dd2253531
  oneValue : ValueAt out.mem ((Secp256k1PointMul.X86_64.modulus base).base + 40#64) = 0x1000003d1
  b3Value : ValueAt out.mem (b3 base).base = 0x1500005025
  reduced : Reduced out.mem (Secp256k1PointMul.X86_64.source out).base
  point : Secp256k1PointDouble.Valid (pointAt out.mem (Secp256k1PointMul.X86_64.source out).base)

private theorem scalar_starts_after (i : Secp256k1PointMul.X86_64.Image) :
    0x3a9 < scalarOffset i := by
  cases i with
  | wrapper => decide +kernel
  | add j => cases j with
    | wrapper => decide +kernel
    | child op => cases op <;> decide +kernel
  | double j => cases j with
    | wrapper => decide +kernel
    | child op => cases op <;> decide +kernel

private theorem scalar_code_nonempty (s : Cpu) (i : Secp256k1PointMul.X86_64.Image) :
    0 < (scalarImage (scalarBase s) i).bytes := by
  change 0 < (scalarImage 0 i).bytes
  cases i with
  | wrapper => decide +kernel
  | add j => cases j with
    | wrapper => decide +kernel
    | child op => cases op <;> decide +kernel
  | double j => cases j with
    | wrapper => decide +kernel
    | child op => cases op <;> decide +kernel

theorem Entry.point_mul_admission {s out : Cpu} {a : Authority} {pre : List Event} (h : Entry s a)
    (site : Site) (kind : site.child = .scalar)
    (past : LinkedReplay (fullFamily s.rip) a s pre out) (g : PointMulRegions site s out)
    (pc : out.rip = scalarBase s) (live : out.ms = none)
    (sp : out.regs.get .rsp = s.regs.get .rsp - 896#64)
    (lr : out.mem.readSize .q (out.regs.get .rsp) = s.rip + BitVec.ofNat 64 (site.offset + 5))
    (imageAligned : s.rip.toNat % 8 = 0) (v : ScalarPointValues (scalarBase s) out) :
    ∃ inv : Invocation (scalarBase s),
      inv.cpu = out ∧ inv.authority = restrictAuthority (scopeAt (scalarBase s) out) a := by
  let localScope := scopeAt (scalarBase s) out
  have targetFit : 920 + site.destination + 96 ≤ (stack s).bytes := by change _ ≤ 1808; cases site <;> decide
  have sourceFit : 920 + site.other + 96 ≤ (stack s).bytes := by change _ ≤ 1808; cases site <;> first | decide | contradiction
  have scalarFit : 920 + site.operand + 32 ≤ (stack s).bytes := by change _ ≤ 1808; cases site <;> decide
  have stackFit : 0 + 912 ≤ (stack s).bytes := by change _ ≤ 1808; decide
  have linkFit : 912 + 8 ≤ (stack s).bytes := by change _ ≤ 1808; decide
  have modFit : 0x17c8 + 72 ≤ (linked s).bytes := by change _ ≤ 0x1998; decide
  have b3Fit : 0x18d8 + 32 ≤ (linked s).bytes := by change _ ≤ 0x1998; decide
  have modRegion : Secp256k1PointMul.X86_64.modulus (scalarBase s) = regionSlice (linked s) 0x17c8 72 := by
    unfold Secp256k1PointMul.X86_64.modulus scalarBase regionSlice linked
    rw [BitVec.add_assoc]
    rfl
  have b3Region : b3 (scalarBase s) = regionSlice (linked s) 0x18d8 32 := by
    unfold b3 Secp256k1PointAdd.X86_64.b3 Secp256k1PointMul.X86_64.addBase scalarBase regionSlice linked
    rw [BitVec.add_assoc, BitVec.add_assoc]
    rfl
  let rd := h.stackRead
  let wr := h.stackWrite
  have uPoint : Crypto.P256.ModPow.X86_64.Readable (Secp256k1PointMul.X86_64.source out) a := by
    rw [g.point]; exact Readable.slice rd _ _ sourceFit
  have uScalar : Crypto.P256.ModPow.X86_64.Readable (scalar out) a := by
    rw [g.scalar]; exact Readable.slice rd _ _ scalarFit
  have uWork : Crypto.P256.ModPow.X86_64.Readable (Secp256k1PointMul.X86_64.stack out) a := by
    rw [g.stack]; exact Readable.slice rd _ _ stackFit
  have wWork : Crypto.P256.ModPow.X86_64.Writable (Secp256k1PointMul.X86_64.stack out) a := by
    rw [g.stack]; exact Writable.slice wr _ _ stackFit
  have wTarget : Crypto.P256.ModPow.X86_64.Writable (Secp256k1PointMul.X86_64.destination out) a := by
    rw [g.result]; exact Writable.slice wr _ _ targetFit
  have uLink : Crypto.P256.ModPow.X86_64.Readable (Secp256k1PointMul.X86_64.link out) a := by
    rw [g.link]; exact Readable.slice rd _ _ linkFit
  have uMod : Crypto.P256.ModPow.X86_64.Readable (Secp256k1PointMul.X86_64.modulus (scalarBase s)) a := by
    rw [modRegion]; exact Readable.slice h.image _ _ modFit
  have uB3 : Crypto.P256.ModPow.X86_64.Readable (b3 (scalarBase s)) a := by
    rw [b3Region]; exact Readable.slice h.image _ _ b3Fit
  have workIn : ∀ p, (Secp256k1PointMul.X86_64.stack out).Contains p → (stack s).Contains p := by
    rw [g.stack]; exact regionSlice_inside _ _ _ rd.extent stackFit
  have targetIn : ∀ p, (Secp256k1PointMul.X86_64.destination out).Contains p → (stack s).Contains p := by
    rw [g.result]; exact regionSlice_inside _ _ _ rd.extent targetFit
  have modIn : ∀ p, (Secp256k1PointMul.X86_64.modulus (scalarBase s)).Contains p → (linked s).Contains p := by
    rw [modRegion]; exact regionSlice_inside _ _ _ h.image.extent modFit
  have b3In : ∀ p, (b3 (scalarBase s)).Contains p → (linked s).Contains p := by
    rw [b3Region]; exact regionSlice_inside _ _ _ h.image.extent b3Fit
  have codeValid (i : Secp256k1PointMul.X86_64.Image) : (scalarImage (scalarBase s) i).Valid := by
    rw [scalar_image_window]; exact regionSlice_valid _ _ _ h.image.extent (scalar_image_fit s i)
  have codeIn (i : Secp256k1PointMul.X86_64.Image) :
      ∀ p, (scalarImage (scalarBase s) i).Contains p → (linked s).Contains p := by
    rw [scalar_image_window]; exact regionSlice_inside _ _ _ h.image.extent (scalar_image_fit s i)
  have returnOffset : site.offset + 5 ≤ 0x3a9 := by cases site <;> first | decide | contradiction
  have returnOutside (i : Secp256k1PointMul.X86_64.Image) :
      ¬ (scalarImage (scalarBase s) i).Contains (out.mem.readSize .q (Secp256k1PointMul.X86_64.link out).base) := by
    change ¬ (scalarImage (scalarBase s) i).Contains (out.mem.readSize .q (out.regs.get .rsp))
    rw [lr, scalar_image_window]
    exact h.return_before_window (returnOffset.trans_lt (scalar_starts_after i))
      (scalar_image_fit s i) (scalar_code_nonempty s i)
  have cfgAligned (offset : Nat) (aligned : offset % 8 = 0) :
      (s.rip + BitVec.ofNat 64 offset).toNat % 8 = 0 := by
    rw [BitVec.toNat_add, BitVec.toNat_ofNat]
    omega
  have sourceBorrow (p : Val) (hit : (Secp256k1PointMul.X86_64.source out).Contains p) : localScope.protected p := by
    classical
    by_cases target : (Secp256k1PointMul.X86_64.destination out).Contains p
    · exact .inr (.inr target)
    · exact .inl (.inr (.inr (.inr (.inr ⟨.inl hit, target⟩))))
  have scalarBorrow (p : Val) (hit : (scalar out).Contains p) : localScope.protected p := by
    classical
    by_cases target : (Secp256k1PointMul.X86_64.destination out).Contains p
    · exact .inr (.inr target)
    · exact .inl (.inr (.inr (.inr (.inr ⟨.inr hit, target⟩))))
  let inv : Invocation (scalarBase s) := {
    cpu := out
    authority := restrictAuthority localScope a
    pc := pc
    live := live
    image := fun i => past.keeps_code (h.executable (.scalar i)) (h.code (.scalar i))
    codeValid := codeValid
    code := fun i => restricted_code (h.executable (.scalar i)) fun j fit =>
      .inl (.inl ⟨i, caller_region_contains_offset _ (codeValid i) j fit⟩)
    continuationCanonical := by
      change canonical (out.mem.readSize .q (out.regs.get .rsp)) = true
      rw [lr]
      exact h.near _ (by cases site <;> decide)
    continuationOutside := returnOutside
    stackValid := uWork.extent
    linkValid := uLink.extent
    sourceValid := uPoint.extent
    scalarValid := uScalar.extent
    destinationValid := wTarget.extent
    modulusValid := uMod.extent
    b3Valid := uB3.extent
    aligned := h.called_height sp
    sourceAligned := by rw [g.point]; exact h.point_slot_aligned _ _ (by cases site <;> decide)
    scalarAligned := by rw [g.scalar]; exact h.point_slot_aligned _ _ (by cases site <;> decide)
    destinationAligned := by rw [g.result]; exact h.point_slot_aligned _ _ (by cases site <;> decide)
    modulusAligned := by rw [modRegion]; exact cfgAligned 0x17c8 (by decide)
    b3Aligned := by rw [b3Region]; exact cfgAligned 0x18d8 (by decide)
    stackInput := by rw [g.stack, g.point]; exact regionSlices_disjoint _ _ _ _ _ rd.extent (by omega) sourceFit
    stackScalar := by rw [g.stack, g.scalar]; exact regionSlices_disjoint _ _ _ _ _ rd.extent (by omega) scalarFit
    stackOutput := by rw [g.stack, g.result]; exact regionSlices_disjoint _ _ _ _ _ rd.extent (by omega) targetFit
    stackLink := by rw [g.stack, g.link]; exact regionSlices_disjoint _ _ _ _ _ rd.extent (by decide) linkFit
    stackCode := fun i => disjoint_subsets h.stackCode workIn (codeIn i)
    stackModulus := disjoint_subsets h.stackCode workIn modIn
    stackB3 := disjoint_subsets h.stackCode workIn b3In
    outputLink := by
      rw [g.result, g.link]
      intro p hit
      exact regionSlices_disjoint _ _ _ _ _ rd.extent (by omega : 912 + 8 ≤ 920 + site.destination) targetFit p hit.symm
    outputCode := fun i => disjoint_subsets h.stackCode targetIn (codeIn i)
    outputModulus := disjoint_subsets h.stackCode targetIn modIn
    outputB3 := disjoint_subsets h.stackCode targetIn b3In
    inputRead := fun p hit => ⟨(uPoint.read p hit).1, (uPoint.read p hit).2, sourceBorrow p hit⟩
    scalarRead := fun p hit => ⟨(uScalar.read p hit).1, (uScalar.read p hit).2, scalarBorrow p hit⟩
    stackRead := fun p hit => ⟨(uWork.read p hit).1, (uWork.read p hit).2, .inr (.inl hit)⟩
    stackWrite := fun p hit => ⟨(wWork.write p hit).1, (wWork.write p hit).2, .inl hit⟩
    linkRead := fun p hit => ⟨(uLink.read p hit).1, (uLink.read p hit).2, .inl (.inr (.inl hit))⟩
    outputWrite := fun p hit => ⟨(wTarget.write p hit).1, (wTarget.write p hit).2, .inr hit⟩
    modulusRead := fun p hit => ⟨(uMod.read p hit).1, (uMod.read p hit).2, .inl (.inr (.inr (.inl hit)))⟩
    b3Read := fun p hit => ⟨(uB3.read p hit).1, (uB3.read p hit).2, .inl (.inr (.inr (.inr (.inl hit))))⟩
    modulusValue := v.modulusValue
    inverseValue := v.inverseValue
    oneValue := v.oneValue
    b3Value := v.b3Value
    reduced := v.reduced
    point := v.point
    permissions := ⟨fun _ p => p.2, fun _ p => p.2, fun _ p => p.2⟩
  }
  exact ⟨inv, rfl, rfl⟩

end Discv5.Imported.Secp256k1Verify.X86_64
