import ImportedProofs.Secp256k1Verify.RISCV64.PointGrants

namespace Discv5.Imported.Secp256k1Verify.RISCV64

open Crypto.RISCV64 (CPU Addr Access)
open Crypto.RISCV64.Linked (Replay)
open Crypto.Baseline (Region)
open Crypto.HMACSHA256 (regionSlice regionSlice_inside regionSlices_disjoint disjoint_subsets)
open Crypto.ARM64.Imported (caller_region_contains_offset)
open Discv5.Imported.Secp256k1PointAffine.RISCV64
  (OctetAgreement scopedView view_octets limbs_octets view_readable view_writable view_executable view_loaded view_scoped
    Readable.slice Writable.slice Readable.replay Writable.replay)
open Discv5.Imported.Secp256k1PointMul.RISCV64
  (Invocation ValueAt Reduced pointAt scalar modulus b3 scopeAt privateBytes)

set_option maxRecDepth 18000
set_option maxHeartbeats 9000000

def scalarBase (s : CPU) : Addr := s.pc + 0xa20#64

abbrev scalarFetch := Secp256k1PointMul.RISCV64.fetchRegion
abbrev scalarImage := Secp256k1PointMul.RISCV64.imageRegion

noncomputable def scalarView (s out : CPU) : CPU := scopedView (scopeAt (scalarBase s) out) out

structure ScalarPointValues (base : Addr) (out : CPU) : Prop where
  modulusValue : ValueAt out.mem (modulus base).base = Secp256k1PointDouble.prime
  inverseValue : (out.mem.read64 ((modulus base).base + 32#64)).toNat = 0xd838091dd2253531
  oneValue : ValueAt out.mem ((modulus base).base + 40#64) = 0x1000003d1
  b3Value : ValueAt out.mem (b3 base).base = 0x1500005025
  reduced : Reduced out.mem (Secp256k1PointMul.RISCV64.source out).base
  point : Secp256k1PointDouble.Valid (pointAt out.mem (Secp256k1PointMul.RISCV64.source out).base)

private theorem scalar_fetch (s : CPU) (i : Secp256k1PointMul.RISCV64.Image) :
    scalarFetch (scalarBase s) i = fetchRegion s.pc (.multiply i) := rfl

private theorem scalar_starts_after (i : Secp256k1PointMul.RISCV64.Image) :
    0x640 < imageOffset (.multiply i) := by
  cases i with
  | wrapper => decide +kernel
  | add j => cases j with
    | wrapper => decide +kernel
    | child op => cases op <;> decide +kernel
  | double j => cases j with
    | wrapper => decide +kernel
    | child op => cases op <;> decide +kernel

private theorem scalar_code_subset {s : CPU} (i : Secp256k1PointMul.RISCV64.Image) (p : Addr)
    (hit : (scalarImage (scalarBase s) i).Contains p) : (scalarFetch (scalarBase s) i).Contains p := by
  have region : scalarFetch (scalarBase s) i =
      ⟨(scalarImage (scalarBase s) i).base, (scalarImage (scalarBase s) i).bytes + 2⟩ := rfl
  rw [region]
  exact ⟨hit.1, by have := hit.2; change p.toNat < (scalarImage (scalarBase s) i).base.toNat +
    ((scalarImage (scalarBase s) i).bytes + 2); omega⟩

theorem CallableEntry.point_mul_admission {s u out : CPU} {pre : List (List Access)} (c : CallableEntry s)
    (site : Site) (kind : site.child = .scalar)
    (past : Replay (images s.pc) s pre out) (sp : u.reg 2 = s.reg 2 - 944#64)
    (call : CallOperands site s.pc u out) (v : ScalarPointValues (scalarBase s) out) :
    ∃ inv : Invocation (scalarBase s), inv.cpu = scalarView s out := by
  let h := c.geometry
  let g := site.point_mul_regions kind sp call
  let localScope := scopeAt (scalarBase s) out
  have targetFit : 992 + site.destination + 96 ≤ (stack s).bytes := by
    change _ ≤ 1936
    cases site <;> decide
  have pointFit : 992 + site.other + 96 ≤ (stack s).bytes := by
    change _ ≤ 1936
    cases site <;> decide
  have scalarFit : 992 + site.operand + 32 ≤ (stack s).bytes := by
    change _ ≤ 1936
    cases site <;> decide
  have stackFit : 0 + 992 ≤ (stack s).bytes := by change _ ≤ 1936; decide
  have modulusFit : 0x17b8 + 72 ≤ (linked s).bytes := by change _ ≤ 0x1988; decide
  have b3Fit : 0x18c8 + 32 ≤ (linked s).bytes := by change _ ≤ 0x1988; decide
  have modulusRegion : modulus (scalarBase s) = regionSlice (linked s) 0x17b8 72 := by
    unfold modulus scalarBase regionSlice linked
    rw [BitVec.add_assoc]
    rfl
  have b3Region : b3 (scalarBase s) = regionSlice (linked s) 0x18c8 32 := by
    unfold b3 Secp256k1PointAdd.RISCV64.b3 Secp256k1PointMul.RISCV64.addBase scalarBase regionSlice linked
    rw [BitVec.add_assoc, BitVec.add_assoc]
    rfl
  have rd := Readable.replay h.stackRead past
  have wr := Writable.replay h.stackWrite past
  have code := Readable.replay h.imageRead past
  have pRead : Crypto.P256.ModPow.RISCV64.Readable out.mem (Secp256k1PointMul.RISCV64.source out) := by
    rw [g.point]
    exact Readable.slice rd _ _ (by cases site <;> decide) pointFit
  have kRead : Crypto.P256.ModPow.RISCV64.Readable out.mem (scalar out) := by
    rw [g.scalar]
    exact Readable.slice rd _ _ (by cases site <;> decide) scalarFit
  have workRead : Crypto.P256.ModPow.RISCV64.Readable out.mem (Secp256k1PointMul.RISCV64.stack out) := by
    rw [g.stack]
    exact Readable.slice rd _ _ (by decide) stackFit
  have workWrite : Crypto.P256.ModPow.RISCV64.Writable out.mem (Secp256k1PointMul.RISCV64.stack out) := by
    rw [g.stack]
    exact Writable.slice wr _ _ (by decide) stackFit
  have targetWrite : Crypto.P256.ModPow.RISCV64.Writable out.mem (Secp256k1PointMul.RISCV64.destination out) := by
    rw [g.result]
    exact Writable.slice wr _ _ (by cases site <;> decide) targetFit
  have modRead : Crypto.P256.ModPow.RISCV64.Readable out.mem (modulus (scalarBase s)) := by
    rw [modulusRegion]
    exact Readable.slice code _ _ (by decide) modulusFit
  have b3Read : Crypto.P256.ModPow.RISCV64.Readable out.mem (b3 (scalarBase s)) := by
    rw [b3Region]
    exact Readable.slice code _ _ (by decide) b3Fit
  have workStack : ∀ p, (Secp256k1PointMul.RISCV64.stack out).Contains p → (stack s).Contains p := by
    rw [g.stack]
    exact regionSlice_inside _ _ _ rd.extent stackFit
  have targetStack : ∀ p, (Secp256k1PointMul.RISCV64.destination out).Contains p → (stack s).Contains p := by
    rw [g.result]
    exact regionSlice_inside _ _ _ rd.extent targetFit
  have modImage : ∀ p, (modulus (scalarBase s)).Contains p → (linked s).Contains p := by
    rw [modulusRegion]
    exact regionSlice_inside _ _ _ code.extent modulusFit
  have b3Image : ∀ p, (b3 (scalarBase s)).Contains p → (linked s).Contains p := by
    rw [b3Region]
    exact regionSlice_inside _ _ _ code.extent b3Fit
  have returnOffset : site.offset + 4 ≤ 0x640 := by
    cases site <;> first | decide | contradiction
  have returnOutside (i : Secp256k1PointMul.RISCV64.Image) :
      ¬ (scalarImage (scalarBase s) i).Contains (out.reg 1) := by
    intro hit
    have inside := scalar_code_subset i _ hit
    rw [scalar_fetch, call.link] at inside
    exact h.return_before_fetch (.multiply i) (returnOffset.trans_lt (scalar_starts_after i)) inside
  have fetchIn (i : Secp256k1PointMul.RISCV64.Image) :
      ∀ p, (scalarFetch (scalarBase s) i).Contains p → (linked s).Contains p := by
    rw [scalar_fetch]
    exact h.fetch_region_inside _
  have fetchValid (i : Secp256k1PointMul.RISCV64.Image) : (scalarFetch (scalarBase s) i).Valid := by
    rw [scalar_fetch]
    exact h.fetch_valid _
  have exec (i : Secp256k1PointMul.RISCV64.Image) :
      (scalarView s out).mem.canExec (scalarFetch (scalarBase s) i).base
        (scalarFetch (scalarBase s) i).bytes = true := by
    apply view_executable
    · rw [scalar_fetch]
      exact c.exec_after past _
    · intro j hi
      exact .inl (.inl ⟨i, caller_region_contains_offset _ (fetchValid i) j hi⟩)
  have sourceBorrow (p : Addr) (hit : (Secp256k1PointMul.RISCV64.source out).Contains p) : localScope.protected p := by
    classical
    by_cases target : (Secp256k1PointMul.RISCV64.destination out).Contains p
    · exact .inr (.inr target)
    · exact .inl (.inr (.inr (.inr ⟨.inl hit, target⟩)))
  have scalarBorrow (p : Addr) (hit : (scalar out).Contains p) : localScope.protected p := by
    classical
    by_cases target : (Secp256k1PointMul.RISCV64.destination out).Contains p
    · exact .inr (.inr target)
    · exact .inl (.inr (.inr (.inr ⟨.inr hit, target⟩)))
  obtain ⟨room, align⟩ := h.frame_height sp call
  let inv : Invocation (scalarBase s) := {
    cpu := scalarView s out
    pc := by change out.pc = _; rw [call.pc, kind]; rfl
    loaded := view_loaded (loaded_multiply (past.keeps_code h.loaded))
    codeValid := fetchValid
    codeAligned := fun i => by
      change (scalarFetch (scalarBase s) i).base.toNat % 2 = 0
      rw [scalar_fetch]
      exact (h.executable (.multiply i)).align
    codeExecutable := exec
    stackSize := room
    stackAligned := align
    returnAligned := by change (out.reg 1).toNat % 2 = 0; exact h.link_even_after site call
    returnOutside := returnOutside
    sourceValid := pRead.extent
    scalarValid := kRead.extent
    destinationValid := targetWrite.extent
    modulusValid := modRead.extent
    b3Valid := b3Read.extent
    stackInput := by
      change (Secp256k1PointMul.RISCV64.stack out).Disjoint (Secp256k1PointMul.RISCV64.source out)
      rw [g.stack, g.point]
      exact regionSlices_disjoint _ _ _ _ _ rd.extent (by omega) pointFit
    stackScalar := by
      change (Secp256k1PointMul.RISCV64.stack out).Disjoint (scalar out)
      rw [g.stack, g.scalar]
      exact regionSlices_disjoint _ _ _ _ _ rd.extent (by omega) scalarFit
    stackOutput := by
      change (Secp256k1PointMul.RISCV64.stack out).Disjoint (Secp256k1PointMul.RISCV64.destination out)
      rw [g.stack, g.result]
      exact regionSlices_disjoint _ _ _ _ _ rd.extent (by omega) targetFit
    stackCode := fun i => disjoint_subsets h.stackImage workStack (fetchIn i)
    stackModulus := disjoint_subsets h.stackImage workStack modImage
    stackB3 := disjoint_subsets h.stackImage workStack b3Image
    outputCode := fun i => disjoint_subsets h.stackImage targetStack (fetchIn i)
    outputModulus := disjoint_subsets h.stackImage targetStack modImage
    outputB3 := disjoint_subsets h.stackImage targetStack b3Image
    inputRead := view_readable pRead sourceBorrow
    scalarRead := view_readable kRead scalarBorrow
    stackRead := view_readable (scope := localScope) workRead (fun _ hit => .inr (.inl hit))
    stackWrite := view_writable (scope := localScope) workWrite (fun _ hit => .inl hit)
    outputWrite := view_writable (scope := localScope) targetWrite (fun _ hit => .inr hit)
    modulusRead := view_readable (scope := localScope) modRead (fun _ hit => .inl (.inr (.inl hit)))
    b3Read := view_readable (scope := localScope) b3Read (fun _ hit => .inl (.inr (.inr (.inl hit))))
    modulusValue := v.modulusValue
    inverseValue := v.inverseValue
    oneValue := v.oneValue
    b3Value := v.b3Value
    reduced := by
      have same : OctetAgreement (scalarView s out) out := view_octets localScope out
      constructor
      · change (Crypto.P256.ModAdd.RISCV64.readLimbs (scalarView s out).mem (out.reg 12)).value < _
        rw [limbs_octets same.memory]
        exact v.reduced.x
      · change (Crypto.P256.ModAdd.RISCV64.readLimbs (scalarView s out).mem (out.reg 12 + 32#64)).value < _
        rw [limbs_octets same.memory]
        exact v.reduced.y
      · change (Crypto.P256.ModAdd.RISCV64.readLimbs (scalarView s out).mem (out.reg 12 + 64#64)).value < _
        rw [limbs_octets same.memory]
        exact v.reduced.z
    point := v.point
    permissions := view_scoped _ _
  }
  exact ⟨inv, rfl⟩

end Discv5.Imported.Secp256k1Verify.RISCV64
