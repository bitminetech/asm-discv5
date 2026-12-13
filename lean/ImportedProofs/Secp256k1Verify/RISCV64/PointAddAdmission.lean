import ImportedProofs.Secp256k1Verify.RISCV64.PointGrants

namespace Discv5.Imported.Secp256k1Verify.RISCV64

open Crypto.RISCV64 (CPU Addr Access)
open Crypto.RISCV64.Linked (Replay)
open Crypto.Baseline (Region)
open Crypto.HMACSHA256 (regionSlice regionSlice_inside regionSlices_disjoint disjoint_subsets)
open Crypto.ARM64.Imported (caller_region_contains_offset)
open Discv5.Imported.Secp256k1PointAffine.RISCV64
  (OctetAgreement scopedView view_octets limbs_octets view_readable view_writable view_executable
    view_loaded view_scoped Readable.slice Writable.slice Readable.replay Writable.replay)
open Discv5.Imported.Secp256k1PointAdd.RISCV64
  (Invocation ValueAt pointAt modulus b3 scopeAt codeRegion)

set_option maxRecDepth 18000
set_option maxHeartbeats 9500000

def sumBase (s : CPU) : Addr := s.pc + 0xb80#64

noncomputable def sumView (s out : CPU) : CPU := scopedView (scopeAt (sumBase s) out) out

structure PointAddValues (base : Addr) (out : CPU) : Prop where
  modulusValue : ValueAt out.mem (modulus base).base = Secp256k1PointDouble.prime
  inverseValue : (out.mem.read64 ((modulus base).base + 32#64)).toNat = 0xd838091dd2253531
  b3Value : ValueAt out.mem (b3 base).base = 0x1500005025
  xReduced : ∀ i : Secp256k1PointAdd.RISCV64.Input, ValueAt out.mem (Secp256k1PointAdd.RISCV64.source out i).base < Secp256k1PointDouble.prime
  yReduced : ∀ i : Secp256k1PointAdd.RISCV64.Input, ValueAt out.mem ((Secp256k1PointAdd.RISCV64.source out i).base + 32#64) < Secp256k1PointDouble.prime
  zReduced : ∀ i : Secp256k1PointAdd.RISCV64.Input, ValueAt out.mem ((Secp256k1PointAdd.RISCV64.source out i).base + 64#64) < Secp256k1PointDouble.prime
  point : ∀ i : Secp256k1PointAdd.RISCV64.Input, Secp256k1PointDouble.Valid (pointAt out.mem (Secp256k1PointAdd.RISCV64.source out i).base)

private theorem sum_fetch (s : CPU) (i : Secp256k1PointAdd.RISCV64.Image) :
    Secp256k1PointAdd.RISCV64.fetchRegion (sumBase s) i = fetchRegion s.pc (.add i) := rfl

private theorem sum_starts_after (i : Secp256k1PointAdd.RISCV64.Image) :
    0x64a < imageOffset (.add i) := by
  cases i with
  | wrapper => decide +kernel
  | child op => cases op <;> decide +kernel

theorem CallableEntry.point_add_admission {s u out : CPU} {pre : List (List Access)} (c : CallableEntry s)
    (past : Replay (images s.pc) s pre out) (sp : u.reg 2 = s.reg 2 - 944#64)
    (call : CallOperands .sum s.pc u out) (v : PointAddValues (sumBase s) out) :
    ∃ inv : Invocation (sumBase s), inv.cpu = sumView s out := by
  let h := c.geometry
  let g := point_add_regions sp call
  let localScope := scopeAt (sumBase s) out
  have targetFit : 1376 + 96 ≤ (stack s).bytes := by change _ ≤ 1936; decide
  have inputFit (i : Secp256k1PointAdd.RISCV64.Input) : 1184 + i.offset + 96 ≤ (stack s).bytes := by change _ ≤ 1936; cases i <;> decide
  have stackFit : 400 + 592 ≤ (stack s).bytes := by change _ ≤ 1936; decide
  have modulusFit : 0x17b8 + 40 ≤ (linked s).bytes := by change _ ≤ 0x1988; decide
  have b3Fit : 0x18c8 + 32 ≤ (linked s).bytes := by change _ ≤ 0x1988; decide
  have modulusRegion : modulus (sumBase s) = regionSlice (linked s) 0x17b8 40 := by
    unfold modulus sumBase regionSlice linked
    rw [BitVec.add_assoc]
    rfl
  have b3Region : b3 (sumBase s) = regionSlice (linked s) 0x18c8 32 := by
    unfold b3 sumBase regionSlice linked
    rw [BitVec.add_assoc]
    rfl
  have inputRegion (i : Secp256k1PointAdd.RISCV64.Input) :
      Secp256k1PointAdd.RISCV64.source out i = regionSlice (stack s) (1184 + i.offset) 96 := by
    rw [g.source]
    unfold pointSlot
    congr 1
    omega
  have targetRegion : Secp256k1PointAdd.RISCV64.destination out = regionSlice (stack s) 1376 96 := g.result
  have rd := Readable.replay h.stackRead past
  have wr := Writable.replay h.stackWrite past
  have code := Readable.replay h.imageRead past
  have sourceRead (i : Secp256k1PointAdd.RISCV64.Input) : Crypto.P256.ModPow.RISCV64.Readable out.mem (Secp256k1PointAdd.RISCV64.source out i) := by
    rw [inputRegion]
    exact Readable.slice rd _ _ (by cases i <;> decide) (inputFit i)
  have workRead : Crypto.P256.ModPow.RISCV64.Readable out.mem (Secp256k1PointAdd.RISCV64.stack out) := by
    rw [g.stack]
    exact Readable.slice rd _ _ (by decide) stackFit
  have workWrite : Crypto.P256.ModPow.RISCV64.Writable out.mem (Secp256k1PointAdd.RISCV64.stack out) := by
    rw [g.stack]
    exact Writable.slice wr _ _ (by decide) stackFit
  have targetWrite : Crypto.P256.ModPow.RISCV64.Writable out.mem (Secp256k1PointAdd.RISCV64.destination out) := by
    rw [targetRegion]
    exact Writable.slice wr _ _ (by decide) targetFit
  have modRead : Crypto.P256.ModPow.RISCV64.Readable out.mem (modulus (sumBase s)) := by
    rw [modulusRegion]
    exact Readable.slice code _ _ (by decide) modulusFit
  have b3Read : Crypto.P256.ModPow.RISCV64.Readable out.mem (b3 (sumBase s)) := by
    rw [b3Region]
    exact Readable.slice code _ _ (by decide) b3Fit
  have workStack : ∀ p, (Secp256k1PointAdd.RISCV64.stack out).Contains p → (stack s).Contains p := by
    rw [g.stack]
    exact regionSlice_inside _ _ _ rd.extent stackFit
  have targetStack : ∀ p, (Secp256k1PointAdd.RISCV64.destination out).Contains p → (stack s).Contains p := by
    rw [targetRegion]
    exact regionSlice_inside _ _ _ rd.extent targetFit
  have modImage : ∀ p, (modulus (sumBase s)).Contains p → (linked s).Contains p := by
    rw [modulusRegion]
    exact regionSlice_inside _ _ _ code.extent modulusFit
  have b3Image : ∀ p, (b3 (sumBase s)).Contains p → (linked s).Contains p := by
    rw [b3Region]
    exact regionSlice_inside _ _ _ code.extent b3Fit
  have returnOutside (i : Secp256k1PointAdd.RISCV64.Image) : ¬ (codeRegion (sumBase s) i).Contains (out.reg 1) := by
    intro hit
    have inside := Secp256k1PointAdd.RISCV64.code_inside hit
    rw [sum_fetch, call.link] at inside
    exact h.return_before_fetch (.add i) (sum_starts_after i) inside
  have fetchIn (i : Secp256k1PointAdd.RISCV64.Image) :
      ∀ p, (Secp256k1PointAdd.RISCV64.fetchRegion (sumBase s) i).Contains p → (linked s).Contains p := by
    rw [sum_fetch]
    exact h.fetch_region_inside _
  have fetchValid (i : Secp256k1PointAdd.RISCV64.Image) :
      (Secp256k1PointAdd.RISCV64.fetchRegion (sumBase s) i).Valid := by
    rw [sum_fetch]
    exact h.fetch_valid _
  have exec (i : Secp256k1PointAdd.RISCV64.Image) :
      (sumView s out).mem.canExec (Secp256k1PointAdd.RISCV64.fetchRegion (sumBase s) i).base
        (Secp256k1PointAdd.RISCV64.fetchRegion (sumBase s) i).bytes = true := by
    apply view_executable
    · rw [sum_fetch]; exact c.exec_after past _
    · intro j hi; exact .inl (.inl ⟨i, caller_region_contains_offset _ (fetchValid i) j hi⟩)
  have borrow (i : Secp256k1PointAdd.RISCV64.Input) (p : Addr) (hit : (Secp256k1PointAdd.RISCV64.source out i).Contains p) :
      localScope.protected p := by
    classical
    by_cases target : (Secp256k1PointAdd.RISCV64.destination out).Contains p
    · exact .inr (.inr target)
    · exact .inl (.inr (.inr (.inr ⟨⟨i, hit⟩, target⟩)))
  have same : OctetAgreement (sumView s out) out := view_octets localScope out
  have sameValue (p : Addr) : ValueAt (sumView s out).mem p = ValueAt out.mem p :=
    congrArg Crypto.P256.ModAdd.Words.value (limbs_octets same.memory p)
  obtain ⟨room, align⟩ := h.frame_height sp call
  let inv : Invocation (sumBase s) := {
    cpu := sumView s out
    pc := call.pc
    loaded := view_loaded (loaded_add (past.keeps_code h.loaded))
    codeValid := fetchValid
    codeAligned := fun i => by rw [sum_fetch]; exact (h.executable (.add i)).align
    codeExecutable := exec
    stackSize := by change 592 ≤ (out.reg 2).toNat; omega
    stackAligned := align
    returnAligned := by change (out.reg 1).toNat % 2 = 0; exact h.link_even_after .sum call
    returnOutside := returnOutside
    compatible := fun i => .inr (by
      change (Secp256k1PointAdd.RISCV64.destination out).Disjoint (Secp256k1PointAdd.RISCV64.source out i)
      rw [targetRegion, inputRegion]
      intro p hp
      exact regionSlices_disjoint _ _ _ _ _ rd.extent (by cases i <;> decide) targetFit p hp.symm)
    stackInput := fun i => by
      change (Secp256k1PointAdd.RISCV64.stack out).Disjoint (Secp256k1PointAdd.RISCV64.source out i)
      rw [g.stack, inputRegion]
      exact regionSlices_disjoint _ _ _ _ _ rd.extent (by omega) (inputFit i)
    stackOutput := by
      change (Secp256k1PointAdd.RISCV64.stack out).Disjoint (Secp256k1PointAdd.RISCV64.destination out)
      rw [g.stack, targetRegion]
      exact regionSlices_disjoint _ _ _ _ _ rd.extent (by decide) targetFit
    stackCode := fun i => disjoint_subsets h.stackImage workStack (fetchIn i)
    stackModulus := disjoint_subsets h.stackImage workStack modImage
    stackB3 := disjoint_subsets h.stackImage workStack b3Image
    outputCode := fun i => disjoint_subsets h.stackImage targetStack (fetchIn i)
    outputModulus := disjoint_subsets h.stackImage targetStack modImage
    outputB3 := disjoint_subsets h.stackImage targetStack b3Image
    inputRead := fun i => view_readable (sourceRead i) (borrow i)
    stackRead := view_readable (scope := localScope) workRead (fun _ hit => .inr (.inl hit))
    stackWrite := view_writable (scope := localScope) workWrite (fun _ hit => .inl hit)
    outputWrite := view_writable (scope := localScope) targetWrite (fun _ hit => .inr hit)
    modulusRead := view_readable (scope := localScope) modRead (fun _ hit => .inl (.inr (.inl hit)))
    b3Read := view_readable (scope := localScope) b3Read (fun _ hit => .inl (.inr (.inr (.inl hit))))
    modulusValue := (sameValue _).trans v.modulusValue
    inverseValue := v.inverseValue
    b3Value := (sameValue _).trans v.b3Value
    xReduced := fun i => (sameValue _).trans_lt (v.xReduced i)
    yReduced := fun i => (sameValue _).trans_lt (v.yReduced i)
    zReduced := fun i => (sameValue _).trans_lt (v.zReduced i)
    point := fun i => by
      change Secp256k1PointDouble.Valid (pointAt (sumView s out).mem (Secp256k1PointAdd.RISCV64.source out i).base)
      unfold pointAt
      rw [sameValue, sameValue, sameValue]
      exact v.point i
    permissions := view_scoped _ _
  }
  exact ⟨inv, rfl⟩

end Discv5.Imported.Secp256k1Verify.RISCV64
