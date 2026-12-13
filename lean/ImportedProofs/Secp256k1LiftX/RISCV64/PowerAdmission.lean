import ImportedProofs.Secp256k1LiftX.RISCV64.PowerStage
import ImportedProofs.Secp256k1LiftX.Arithmetic
import ImportedProofs.Secp256k1PointAffine.RISCV64.MemoryGrants

namespace Discv5.Imported.Secp256k1LiftX.RISCV64

open Crypto.RISCV64 (CPU Addr Access)
open Crypto.RISCV64.Linked (Loaded Replay)
open Crypto.HMACSHA256 (regionSlice regionSlice_valid regionSlice_inside regionSlices_disjoint disjoint_subsets)
open Crypto.ARM64.Imported (caller_region_contains_offset)
open Crypto.P256.ModPow (encodeMont)
open Crypto.P256.ModPow.RISCV64 (Invocation Image imagesAt codeRegion Readable Writable
  stack destination input configuration exponentInput scopeAt initialModulus initialInverse initialBase initialOne)
open Crypto.P256.ModAdd.RISCV64 (readLimbs)
open Crypto.X25519.Invert.RISCV64 (observations)
open Discv5.Imported.Secp256k1PointAffine.RISCV64
  (view_readable view_writable view_executable view_loaded view_scoped)

structure PowerResources (initial before : CPU) : Prop where
  site : before.pc = initial.pc + BitVec.ofNat 64 CallSite.candidate.startOffset
  stacked : before.reg 2 = initial.reg 2 - 304#64
  pool : before.reg 27 = initial.pc + 0x1068#64
  ready : Grants initial.pc before
  codeAligned : initial.pc.toNat % 2 = 0
  stackSize : 512 ≤ (initial.reg 2).toNat
  stackAligned : (initial.reg 2).toNat % 16 = 0
  stackRead : Readable before.mem (stackAt initial)
  stackWrite : Writable before.mem (stackAt initial)
  imageValid : (imageAt initial).Valid
  executable : ∀ r, before.mem.canExec (fetchRegion initial.pc r).base (fetchRegion initial.pc r).bytes = true
  stackCode : (stackAt initial).Disjoint (imageAt initial)
  field : Readable before.mem (fieldRecord initial)
  exponent : Readable before.mem (exponentRecord initial)
  fieldValue : (readLimbs before.mem (fieldRecord initial).base).value = prime
  inverseValue : (before.mem.read64 ((fieldRecord initial).base + 32#64)).toNat = 0xd838091dd2253531
  oneValue : (readLimbs before.mem ((fieldRecord initial).base + 40#64)).value = 0x1000003d1
  baseValue : (readLimbs before.mem (CallSite.candidate.pointers before).2.1).value < prime

private def liftImage : Image → Routine
  | .power => .power
  | .multiply => .multiply

private theorem child_address (base : Addr) (r : Image) :
    (imagesAt (powBase base)).address r = (images base).address (liftImage r) := by
  cases r
  · rfl
  · exact power_uses_multiply base

private theorem child_region (base : Addr) (r : Image) :
    codeRegion (powBase base) r = fetchRegion base (liftImage r) := by
  unfold codeRegion fetchRegion
  rw [child_address]
  cases r <;> rfl

private theorem child_loaded {base : Addr} {m : Crypto.RISCV64.Memory}
    (loaded : Loaded (images base) m) : Loaded (imagesAt (powBase base)) m where
  bytes r := by
    cases r
    · exact loaded.bytes .power
    · simpa only [child_address] using loaded.bytes .multiply
  readOnly r := by
    cases r
    · exact loaded.readOnly .power
    · simpa only [child_address] using loaded.readOnly .multiply

private theorem child_aligned {initial before : CPU} (c : PowerResources initial before) (r : Image) :
    ((imagesAt (powBase initial.pc)).address r).toNat % 2 = 0 := by
  rw [child_address]
  have even := c.codeAligned
  cases r
  · change (initial.pc + 0x960#64).toNat % 2 = 0
    rw [BitVec.toNat_add]
    change (initial.pc.toNat + 0x960) % 2 ^ 64 % 2 = 0
    omega
  · change (initial.pc + 0xa30#64).toNat % 2 = 0
    rw [BitVec.toNat_add]
    change (initial.pc.toNat + 0xa30) % 2 ^ 64 % 2 = 0
    omega

set_option maxRecDepth 18000 in
set_option maxHeartbeats 4500000 in
noncomputable def PowerResources.invocation {initial before : CPU} (c : PowerResources initial before) :
    Invocation (powBase initial.pc) := by
  let e := CallSite.candidate.entered before
  have atCall : EnteredChild .candidate initial.pc before e := CallSite.candidate.enters c.site
  have g := power_geometry c.site c.stacked c.pool
  have rd : Readable e.mem (stackAt initial) := atCall.memory ▸ c.stackRead
  have wr : Writable e.mem (stackAt initial) := atCall.memory ▸ c.stackWrite
  have workRead : Readable e.mem (stack e) := by
    rw [g.work]
    exact Discv5.Imported.Secp256k1PointAffine.RISCV64.Readable.slice rd 0 208 (by decide) (by change 208 ≤ 512; decide)
  have workWrite : Writable e.mem (stack e) := by
    rw [g.work]
    exact Discv5.Imported.Secp256k1PointAffine.RISCV64.Writable.slice wr 0 208 (by decide) (by change 208 ≤ 512; decide)
  have sourceRead : Readable e.mem (input e) := by
    rw [g.radicand]
    exact Discv5.Imported.Secp256k1PointAffine.RISCV64.Readable.slice rd 240 32 (by decide) (by change 272 ≤ 512; decide)
  have targetWrite : Writable e.mem (destination e) := by
    rw [g.result]
    exact Discv5.Imported.Secp256k1PointAffine.RISCV64.Writable.slice wr 272 32 (by decide) (by change 304 ≤ 512; decide)
  have exponentRead : Readable e.mem (exponentInput e) := by rw [g.exponent, atCall.memory]; exact c.exponent
  have tableRead : Readable e.mem (configuration e) := by rw [g.modulus, atCall.memory]; exact c.field
  have workInside := regionSlice_inside (stackAt initial) 0 208 rd.extent (by change 208 ≤ 512; decide)
  have resultInside := regionSlice_inside (stackAt initial) 272 32 rd.extent (by change 304 ≤ 512; decide)
  have exponentInside := regionSlice_inside (imageAt initial) 0x11d8 32 c.imageValid (by change 0x11d8 + 32 ≤ 0x11f8; decide)
  have tableInside := regionSlice_inside (imageAt initial) 0x1068 72 c.imageValid (by change 0x1068 + 72 ≤ 0x11f8; decide)
  have workTarget := g.work_disjoint rd.extent
  have sourceTarget : (input e).Disjoint (destination e) := by
    rw [g.radicand, g.result]
    exact regionSlices_disjoint _ 240 32 272 32 rd.extent (by decide) (by change 304 ≤ 512; decide)
  have resultExponent : (destination e).Disjoint (exponentInput e) := by
    rw [g.result, g.exponent]
    exact disjoint_subsets c.stackCode resultInside exponentInside
  have resultTable : (destination e).Disjoint (configuration e) := by
    rw [g.result, g.modulus]
    exact disjoint_subsets c.stackCode resultInside tableInside
  have scopeCode (r : Image) : (codeRegion (powBase initial.pc) r).Valid := by
    rw [child_region, child_fetch_within]
    exact regionSlice_valid _ _ _ c.imageValid (child_fetch_fits _)
  have room := power_room c.stackAligned c.stackSize (atCall.stack.trans c.stacked)
  have m : initialModulus (powerView initial.pc before) = prime := by
    change (readLimbs e.mem (configuration e).base).value = prime
    rw [g.modulus, atCall.memory]
    exact c.fieldValue
  have inv : initialInverse (powerView initial.pc before) = 0xd838091dd2253531 := by
    change (e.mem.read64 ((configuration e).base + 32#64)).toNat = _
    rw [g.modulus, atCall.memory]
    exact c.inverseValue
  have unit : initialOne (powerView initial.pc before) = 0x1000003d1 := by
    change (readLimbs e.mem ((configuration e).base + 40#64)).value = _
    rw [g.modulus, atCall.memory]
    exact c.oneValue
  refine
    { cpu := powerView initial.pc before
      pc := atCall.pc
      code := view_loaded (child_loaded (atCall.memory ▸ c.ready.loaded))
      codeExtent := scopeCode
      codeAligned := child_aligned c
      codeExecutable := ?_
      stackAvailable := room.1
      stackAligned := room.2
      returnAligned := ?_
      source := view_readable sourceRead (fun p hit =>
        .inl (.inr ⟨.inl hit, fun other => sourceTarget p ⟨hit, other⟩⟩))
      exponent := view_readable exponentRead (fun p hit =>
        .inl (.inr ⟨.inr (.inl hit), fun other => resultExponent p ⟨other, hit⟩⟩))
      table := view_readable tableRead (fun p hit =>
        .inl (.inr ⟨.inr (.inr hit), fun other => resultTable p ⟨other, hit⟩⟩))
      target := view_writable (scope := scopeAt _ e) targetWrite (fun _ h => .inr h)
      stackRead := (view_readable (scope := scopeAt _ e) workRead (fun _ h => .inr (.inl h))).bytes
      stackWrite := (view_writable (scope := scopeAt _ e) workWrite (fun _ h => .inl h)).bytes
      stackInput := workTarget.1
      stackExponent := by change (stack e).Disjoint (exponentInput e); rw [g.work, g.exponent]
                          exact disjoint_subsets c.stackCode workInside exponentInside
      stackConfig := by change (stack e).Disjoint (configuration e); rw [g.work, g.modulus]
                        exact disjoint_subsets c.stackCode workInside tableInside
      stackTarget := workTarget.2
      operands := by rw [m, inv]; exact modulus_inverse
      reduced := ?_
      one := by rw [m, unit, montgomery_one]
      permissions := view_scoped _ _ }
  · intro r
    apply view_executable
    · rw [child_region, atCall.memory]
      exact c.executable _
    · intro i hi
      exact .inl (.inl ⟨r, caller_region_contains_offset _ (scopeCode r) i hi⟩)
  · change (e.reg 1).toNat % 2 = 0
    rw [atCall.link]
    change (initial.pc + 0x1fc#64).toNat % 2 = 0
    rw [BitVec.toNat_add]
    have even := c.codeAligned
    change (initial.pc.toNat + 0x1fc) % 2 ^ 64 % 2 = 0
    omega
  · rw [m]
    change (readLimbs e.mem (e.reg 11)).value < prime
    rw [atCall.left, atCall.memory]
    exact c.baseValue

theorem power_from_resources {initial before : CPU} (c : PowerResources initial before) :
    ∃ t, Replay (images initial.pc) before
      (observations CallSite.candidate.code before ++ c.invocation.trace) t ∧
      PowerReturned initial.pc before t :=
  power_stage c.site c.ready c.invocation rfl

end Discv5.Imported.Secp256k1LiftX.RISCV64
