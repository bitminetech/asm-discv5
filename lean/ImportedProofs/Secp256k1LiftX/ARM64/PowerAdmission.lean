import ImportedProofs.Secp256k1LiftX.ARM64.PowerGeometry
import ImportedProofs.Discv5MessageDecrypt.ARM64.OpenEntry

namespace Discv5.Imported.Secp256k1LiftX.ARM64

open Arm64 (State)
open Crypto.ARM64.Imported
open Crypto.Baseline (Region)
open Crypto.ARM64.Linked (LinkedSchedule)
open Crypto.HMACSHA256 (regionSlice regionSlice_valid regionSlice_inside regionSlices_disjoint disjoint_subsets)
open Crypto.P256.ModPow.ARM64
  (Invocation stack destination leftInput constants publicInput wrapperCode multiplierCode scopeAt
    modulusValue inverseWord originalBase exponentInput)
open Crypto.P256.ModAdd.ARM64 (readLimbs)
open Crypto.P256.ModPow (encodeMont)
open Crypto.AES128GCMAE.ARM64 (Readable Writable)
open Discv5.MessageDecrypt.ARM64 (viewMemory_scoped viewMemory_readable viewMemory_writable
  viewMemory_code image_materialized readable_materialized)

structure PowerResources (incoming entry : State) : Prop where
  geometry : PowerGeometry incoming entry
  live : entry.status = .Running
  pc : entry.pc = powAddress incoming.pc
  wrapperLoaded : (images incoming.pc (.arithmetic .pow)).CodeLoaded entry.mem
  mulLoaded : (images incoming.pc (.arithmetic .mul)).CodeLoaded entry.mem
  stackBytes : 160 ≤ entry.sp.toNat
  stackAlignment : entry.sp.toNat % 16 = 0
  returnAlignment : (entry.readReg64 .lr).toNat % 4 = 0
  radicandAlignment : (leftInput entry).base.toNat % 8 = 0
  exponentAlignment : (publicInput entry).base.toNat % 8 = 0
  tableAlignment : (constants entry).base.toNat % 8 = 0
  outputAlignment : (destination entry).base.toNat % 8 = 0
  frame : Writable entry.mem (frameRegion incoming)
  image : Readable entry.mem (linkedRegion incoming.pc)
  separate : (frameRegion incoming).Disjoint (linkedRegion incoming.pc)
  modulus : Crypto.P256.ModMul.Modulus (modulusValue entry) (inverseWord entry)
  reduced : originalBase entry < modulusValue entry
  one : (readLimbs entry.mem (entry.readReg64 .x3 + 40#64)).value =
    Crypto.P256.ModPow.encodeMont (modulusValue entry) 1

private theorem readSlice {m : Arm64.Memory} {r : Region} (grant : Readable m r)
    (off bytes : Nat) (fits : off + bytes ≤ r.bytes) :
    Readable m (regionSlice r off bytes) :=
  ⟨regionSlice_valid r off bytes grant.valid fits,
    fun p hit => grant.bytes p (regionSlice_inside r off bytes grant.valid fits p hit)⟩

private theorem writeSlice {m : Arm64.Memory} {r : Region} (grant : Writable m r)
    (off bytes : Nat) (fits : off + bytes ≤ r.bytes) :
    Writable m (regionSlice r off bytes) :=
  ⟨readSlice grant.toReadable off bytes fits,
    fun p hit => grant.writes p (regionSlice_inside r off bytes grant.toReadable.valid fits p hit)⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 3000000 in
private theorem pow_code_size (base : Word) : (images base (.arithmetic .pow)).code.length = 216 := by
  change (images 0#64 (.arithmetic .pow)).code.length = 216
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 3000000 in
private theorem mul_code_size (base : Word) : (images base (.arithmetic .mul)).code.length = 872 := by
  change (images 0#64 (.arithmetic .mul)).code.length = 872
  decide +kernel

private theorem protected_input (base : Word) (s : State) (p : Word)
    (hit : (leftInput s).Contains p ∨ (publicInput s).Contains p ∨ (constants s).Contains p) :
    (scopeAt (powAddress base) s).protected p := by
  by_cases output : (destination s).Contains p
  · exact .inr (.inr output)
  · exact .inl (.inr (.inr ⟨hit, output⟩))

noncomputable def PowerResources.invocation {incoming entry : State} (r : PowerResources incoming entry) :
    Invocation (powAddress incoming.pc) := by
  let g := r.geometry
  let view := Child.pow.view incoming.pc entry
  let scope := Child.pow.scope incoming.pc entry
  have stackGrant : Writable entry.mem (stack entry) := g.work.symm ▸ writeSlice r.frame 0 160 (by change _ ≤ 448; decide)
  have resultGrant : Writable entry.mem (destination entry) := g.result.symm ▸ writeSlice r.frame 224 32 (by change _ ≤ 448; decide)
  have radixGrant : Readable entry.mem (leftInput entry) := g.radicand.symm ▸
    readSlice r.frame.toReadable 192 32 (by change _ ≤ 448; decide)
  have expGrant : Readable entry.mem (publicInput entry) := g.exponent.symm ▸
    readSlice r.image exponentOffset 32 (by change _ ≤ exponentOffset + 32; decide)
  have modGrant : Readable entry.mem (constants entry) := g.modulus.symm ▸
    readSlice r.image modulusOffset 72 (by change _ ≤ exponentOffset + 32; decide)
  have stackView := viewMemory_writable (scope := scope) stackGrant (fun _ hit => .inl hit)
  have resultView := viewMemory_writable (scope := scope) resultGrant (fun _ hit => .inr hit)
  have radixView := viewMemory_readable (scope := scope) radixGrant
    (fun p hit => protected_input incoming.pc entry p (.inl hit))
  have expView := viewMemory_readable (scope := scope) expGrant
    (fun p hit => protected_input incoming.pc entry p (.inr (.inl hit)))
  have modView := viewMemory_readable (scope := scope) modGrant
    (fun p hit => protected_input incoming.pc entry p (.inr (.inr hit)))
  have frameInside (off bytes : Nat) (fits : off + bytes ≤ 448) :=
    regionSlice_inside (frameRegion incoming) off bytes r.frame.toReadable.valid fits
  have imageInside (off bytes : Nat) (fits : off + bytes ≤ exponentOffset + 32) :=
    regionSlice_inside (linkedRegion incoming.pc) off bytes r.image.valid fits
  have stackInside p (hit : (stack entry).Contains p) := frameInside 0 160 (by decide) p (g.work ▸ hit)
  have resultInside p (hit : (destination entry).Contains p) := frameInside 224 32 (by decide) p (g.result ▸ hit)
  have expInside p (hit : (publicInput entry).Contains p) := imageInside exponentOffset 32 (by decide) p (g.exponent ▸ hit)
  have modInside p (hit : (constants entry).Contains p) := imageInside modulusOffset 72 (by decide) p (g.modulus ▸ hit)
  have codeInside p (hit : (wrapperCode (powAddress incoming.pc)).Contains p) :=
    imageInside powOffset 216 (by decide) p (g.code ▸ hit)
  have mulInside p (hit : (multiplierCode (powAddress incoming.pc)).Contains p) :=
    imageInside mulOffset 872 (by decide) p (g.mul ▸ hit)
  refine {
    cpu := view
    pc := r.pc
    alive := r.live
    code := ?_
    child := ?_
    validCode := g.code.symm ▸ regionSlice_valid _ _ _ r.image.valid (by change _ ≤ exponentOffset + 32; decide)
    validChild := g.mul.symm ▸ regionSlice_valid _ _ _ r.image.valid (by change _ ≤ exponentOffset + 32; decide)
    stackSize := r.stackBytes
    stackAlignment := r.stackAlignment
    returnAlignment := r.returnAlignment
    baseAlignment := r.radicandAlignment
    exponentAlignment := r.exponentAlignment
    tableAlignment := r.tableAlignment
    outputAlignment := r.outputAlignment
    baseValid := radixView.valid
    exponentValid := expView.valid
    tableValid := modView.valid
    outputValid := resultView.toReadable.valid
    stackBase := ?_
    stackExponent := disjoint_subsets r.separate stackInside expInside
    stackTable := disjoint_subsets r.separate stackInside modInside
    stackOutput := ?_
    stackCode := disjoint_subsets r.separate stackInside codeInside
    stackChild := disjoint_subsets r.separate stackInside mulInside
    outputCode := disjoint_subsets r.separate resultInside codeInside
    outputChild := disjoint_subsets r.separate resultInside mulInside
    stackRead := stackView.toReadable.bytes
    stackWrite := stackView.writes
    baseRead := radixView.bytes
    expRead := expView.bytes
    tableRead := modView.bytes
    outputWrite := resultView.writes
    modulo := r.modulus
    baseReduced := r.reduced
    tableOne := r.one
    permissions := viewMemory_scoped scope entry.mem }
  · apply viewMemory_code r.wrapperLoaded
    intro p hit
    rw [pow_code_size] at hit
    exact .inl (.inl hit)
  · apply viewMemory_code r.mulLoaded
    intro p hit
    rw [mul_code_size] at hit
    exact .inl (.inr (.inl hit))
  · change (stack entry).Disjoint (leftInput entry)
    rw [g.work, g.radicand]
    exact regionSlices_disjoint _ _ _ _ _ r.frame.toReadable.valid (by decide)
      (by change _ ≤ 448; decide)
  · change (stack entry).Disjoint (destination entry)
    rw [g.work, g.result]
    exact regionSlices_disjoint _ _ _ _ _ r.frame.toReadable.valid (by decide)
      (by change _ ≤ 448; decide)

theorem PowerResources.invocation_cpu {incoming entry : State} (r : PowerResources incoming entry) :
    r.invocation.cpu = Child.pow.view incoming.pc entry := rfl

theorem PowerResources.materialized {incoming entry : State} (r : PowerResources incoming entry)
    (p : Word) (hit : (Child.pow.scope incoming.pc entry).protected p) :
    entry.mem.isLazyFree p = false := by
  rcases hit with shared | owned
  · rcases shared with wrapper | leaf | operand
    · apply image_materialized r.wrapperLoaded
      rwa [pow_code_size]
    · apply image_materialized r.mulLoaded
      rwa [mul_code_size]
    · rcases operand.1 with radicand | exponent | constants
      · exact readable_materialized r.frame.toReadable p
            (regionSlice_inside _ 192 32 r.frame.toReadable.valid (by change _ ≤ 448; decide)
              p (r.geometry.radicand ▸ radicand))
      · exact readable_materialized r.image p
            (regionSlice_inside _ _ 32 r.image.valid (by change _ ≤ exponentOffset + 32; decide)
              p (r.geometry.exponent ▸ exponent))
      · exact readable_materialized r.image p
            (regionSlice_inside _ _ 72 r.image.valid (by change _ ≤ exponentOffset + 32; decide)
              p (r.geometry.modulus ▸ constants))
  · rcases owned with stack | output
    · exact readable_materialized r.frame.toReadable p
          (regionSlice_inside _ 0 160 r.frame.toReadable.valid (by change _ ≤ 448; decide)
            p (r.geometry.work ▸ stack))
    · exact readable_materialized r.frame.toReadable p
          (regionSlice_inside _ 224 32 r.frame.toReadable.valid (by change _ ≤ 448; decide)
            p (r.geometry.result ▸ output))

theorem PowerResources.scheduled {incoming entry : State} (r : PowerResources incoming entry)
    (world : BorrowEnvironment (wrapperScope incoming) (fun _ => True)) (tick : Nat) :
    ∃ out, LinkedSchedule (images incoming.pc) world tick entry r.invocation.trace out ∧
      ChildEffect entry r.invocation.returned out (wrapperScope incoming)
        (Child.pow.scope incoming.pc entry) := by
  exact power_child_schedule r.invocation rfl (r.geometry.loans r.frame.toReadable.valid r.image.valid)
    r.materialized world tick

private theorem limbOctets {m n : Arm64.Memory} {region : Region} (valid : region.Valid)
    (extent : region.bytes = 32) (same : SameOctetsOn region.Contains m n) :
    readLimbs m region.base = readLimbs n region.base := by
  have word (i : Nat) (fits : i + 8 ≤ 32) :
      m.read64 (region.base + BitVec.ofNat 64 i) = n.read64 (region.base + BitVec.ofNat 64 i) := by
    exact readSized_octets_eq _ _ _ .X64 false (by
      intro j hj
      apply same
      rw [BitVec.add_assoc, ← BitVec.ofNat_add]
      apply caller_region_contains_offset region valid
      rw [extent]
      change j < 8 at hj
      omega)
  have first : m.read64 region.base = n.read64 region.base := by
    simpa only [BitVec.add_zero] using word 0 (by decide)
  unfold readLimbs
  rw [first, word 8 (by decide), word 16 (by decide), word 24 (by decide)]

theorem PowerResources.scheduled_candidate {incoming entry : State} (r : PowerResources incoming entry)
    (world : BorrowEnvironment (wrapperScope incoming) (fun _ => True)) (tick x : Nat)
    (modulus : modulusValue entry = prime) (input : originalBase entry = encodeMont prime (rhs x))
    (exponent : exponentInput entry = sqrtExponent) :
    ∃ out, LinkedSchedule (images incoming.pc) world tick entry r.invocation.trace out ∧
      ChildEffect entry r.invocation.returned out (wrapperScope incoming)
        (Child.pow.scope incoming.pc entry) ∧
      (readLimbs out.mem (entry.readReg64 .x0)).value = encodeMont prime (rootCandidate x) := by
  obtain ⟨out, path, effect⟩ := r.scheduled world tick
  have serial := power_candidate r.invocation
    (out := r.invocation.returned) (fun _ _ => rfl) x modulus input exponent
  have result : (destination entry).Valid := r.invocation.outputValid
  have memory := limbOctets result rfl (m := r.invocation.returned.mem) (n := out.mem)
    (fun p hp => effect.memory.octets p (.inr (.inr hp)))
  refine ⟨out, path, effect, ?_⟩
  change (readLimbs out.mem (destination entry).base).value = _
  rw [← memory]
  exact serial

end Discv5.Imported.Secp256k1LiftX.ARM64
