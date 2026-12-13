import ImportedProofs.Secp256k1PointAffine.RISCV64.PowerValues

namespace Discv5.Imported.Secp256k1PointAffine.RISCV64

open Crypto.RISCV64 (CPU Addr Access)
open Crypto.Baseline (Region BorrowScope)
open Crypto.HMACSHA256 (regionSlice regionSlices_disjoint disjoint_subsets)
open Crypto.P256.ModPow.RISCV64 (Invocation Readable Writable stack destination input configuration exponentInput
  scopeAt run_allowed_after)
open Crypto.X25519.Invert.RISCV64 (observations)
open Crypto.ARM64.Imported (caller_region_contains_offset)

private theorem code_even {s : CPU} (c : WrapperEntry s) (r : PowerSite) :
    ((Crypto.P256.ModPow.RISCV64.imagesAt (powBase s.pc)).address r).toNat % 2 = 0 := by
  have even := c.codeAligned
  cases r
  · change (s.pc + 160#64).toNat % 2 = 0
    rw [BitVec.toNat_add]
    change (s.pc.toNat + 160) % 2 ^ 64 % 2 = 0
    omega
  · change (s.pc + 160#64 + 208#64).toNat % 2 = 0
    rw [BitVec.add_assoc, BitVec.toNat_add]
    change (s.pc.toNat + 368) % 2 ^ 64 % 2 = 0
    omega

private theorem power_code_access {s : CPU} (c : WrapperEntry s) (r : PowerSite) :
    (powerEntry s).mem.canExec (Crypto.P256.ModPow.RISCV64.codeRegion (powBase s.pc) r).base
      (Crypto.P256.ModPow.RISCV64.codeRegion (powBase s.pc) r).bytes = true := by
  let rgn := Crypto.P256.ModPow.RISCV64.codeRegion (powBase s.pc) r
  have code : s.mem.canExec rgn.base rgn.bytes = true := by
    change s.mem.canExec (Crypto.P256.ModPow.RISCV64.codeRegion (powBase s.pc) r).base
      (Crypto.P256.ModPow.RISCV64.codeRegion (powBase s.pc) r).bytes = true
    rw [power_code_region]
    exact c.codeExecutable (imageAtPower r)
  have allowed : (Access.fetch rgn.base rgn.bytes).permitted s.mem = true := by
    have even : rgn.base.toNat % 2 = 0 := code_even c r
    simp [Access.permitted, even, code]
  have kept := run_allowed_after (entry ++ [powerCall]) s _ allowed
  change (Access.fetch rgn.base rgn.bytes).permitted (Crypto.X25519.Invert.RISCV64.execute (entry ++ [powerCall]) s).mem = true at kept
  rw [power_entry_run] at kept
  exact (Bool.and_eq_true_iff.mp kept).2

private theorem source_disjoint {s : CPU} (c : WrapperEntry s) (e : PowerEntered s (powerEntry s)) :
    (stack (powerEntry s)).Disjoint (input (powerEntry s)) :=
  disjoint_subsets c.stackPoint (power_stack_inside c e) (power_source_inside c e)

private theorem exponent_disjoint {s : CPU} (c : WrapperEntry s) (e : PowerEntered s (powerEntry s)) :
    (stack (powerEntry s)).Disjoint (exponentInput (powerEntry s)) := by
  rw [power_exponent e]
  exact disjoint_subsets c.stackCode (power_stack_inside c e) (exponent_inside c)

private theorem config_disjoint {s : CPU} (c : WrapperEntry s) (e : PowerEntered s (powerEntry s)) :
    (stack (powerEntry s)).Disjoint (configuration (powerEntry s)) := by
  rw [power_config e]
  exact disjoint_subsets c.stackCode (power_stack_inside c e) (field_inside c)

private theorem target_disjoint {s : CPU} (c : WrapperEntry s) (e : PowerEntered s (powerEntry s)) :
    (stack (powerEntry s)).Disjoint (destination (powerEntry s)) := by
  rw [power_stack e, power_target e]
  exact regionSlices_disjoint _ _ _ _ _ c.stackRead.extent (by decide) (by change 240 ≤ 384; decide)

private theorem shared_input {s : CPU} (c : WrapperEntry s) (e : PowerEntered s (powerEntry s)) (p : Addr)
    (hit : (input (powerEntry s)).Contains p) : (scopeAt (powBase s.pc) (powerEntry s)).protected p :=
  .inl (.inr ⟨.inl hit, fun o => c.stackPoint p ⟨power_target_inside c e p o, power_source_inside c e p hit⟩⟩)

private theorem shared_exponent {s : CPU} (c : WrapperEntry s) (e : PowerEntered s (powerEntry s)) (p : Addr)
    (hit : (exponentInput (powerEntry s)).Contains p) : (scopeAt (powBase s.pc) (powerEntry s)).protected p := by
  refine .inl (.inr ⟨.inr (.inl hit), ?_⟩)
  intro o
  apply c.stackCode p ⟨power_target_inside c e p o, ?_⟩
  rw [power_exponent e] at hit
  exact exponent_inside c p hit

private theorem shared_config {s : CPU} (c : WrapperEntry s) (e : PowerEntered s (powerEntry s)) (p : Addr)
    (hit : (configuration (powerEntry s)).Contains p) : (scopeAt (powBase s.pc) (powerEntry s)).protected p := by
  refine .inl (.inr ⟨.inr (.inr hit), ?_⟩)
  intro o
  apply c.stackCode p ⟨power_target_inside c e p o, ?_⟩
  rw [power_config e] at hit
  exact field_inside c p hit

private theorem viewed_code {s : CPU} (c : WrapperEntry s) (r : PowerSite) :
    (powerView s).mem.canExec (Crypto.P256.ModPow.RISCV64.codeRegion (powBase s.pc) r).base
      (Crypto.P256.ModPow.RISCV64.codeRegion (powBase s.pc) r).bytes = true := by
  unfold powerView
  apply view_executable (power_code_access c r)
  intro i hi
  exact .inl (.inl ⟨r, caller_region_contains_offset _ (power_code_valid c r) i hi⟩)

private theorem power_native_loaded {s : CPU} (c : WrapperEntry s) :
    Crypto.RISCV64.Linked.Loaded (familyAt s.pc) (powerEntry s).mem :=
  (entry_replay rfl c.image c.exec c.data).keeps_code c.image

private theorem viewed_loaded {s : CPU} (c : WrapperEntry s) :
    Crypto.RISCV64.Linked.Loaded (Crypto.P256.ModPow.RISCV64.imagesAt (powBase s.pc)) (powerView s).mem :=
  view_loaded (Loaded.child (power_native_loaded c))

attribute [local irreducible] powerEntry

set_option maxRecDepth 16000 in
set_option maxHeartbeats 3000000 in
noncomputable def powerInvocation {s : CPU} (c : WrapperEntry s) : Invocation (powBase s.pc) := by
  have e := power_entry s
  have stk := power_stack e
  have dst := power_target e
  have src := power_source e
  have exp := power_exponent e
  have cfg := power_config e
  have rd := Readable.afterPowerEntry c.stackRead
  have wr := Writable.afterPowerEntry c.stackWrite
  have readStack : Readable (powerEntry s).mem (stack (powerEntry s)) := by
    rw [stk]
    exact Readable.slice rd 0 208 (by decide) (by change 208 ≤ 384; decide)
  have writeStack : Writable (powerEntry s).mem (stack (powerEntry s)) := by
    rw [stk]
    exact Writable.slice wr 0 208 (by decide) (by change 208 ≤ 384; decide)
  have writeTarget : Writable (powerEntry s).mem (destination (powerEntry s)) := by
    rw [dst]
    exact Writable.slice wr 208 32 (by decide) (by change 240 ≤ 384; decide)
  have readSource : Readable (powerEntry s).mem (input (powerEntry s)) := by
    rw [src]
    exact Readable.slice (Readable.afterPowerEntry c.input) 64 32 (by decide) (by change 96 ≤ 96; decide)
  have readExp : Readable (powerEntry s).mem (exponentInput (powerEntry s)) := by
    rw [exp]
    exact Readable.afterPowerEntry c.exponent
  have readCfg : Readable (powerEntry s).mem (configuration (powerEntry s)) := by
    rw [cfg]
    exact Readable.afterPowerEntry c.field
  refine
    { cpu := powerView s
      pc := (powerView_octets s).pc.trans e.pc
      code := viewed_loaded c
      codeExtent := power_code_valid c
      codeAligned := code_even c
      codeExecutable := viewed_code c
      stackAvailable := by rw [powerView_reg]; exact (power_room c e).1
      stackAligned := by rw [powerView_reg]; exact (power_room c e).2
      returnAligned := by rw [powerView_reg]; exact power_link_aligned c e
      source := view_readable readSource (shared_input c e)
      exponent := view_readable readExp (shared_exponent c e)
      table := view_readable readCfg (shared_config c e)
      target := view_writable (scope := scopeAt (powBase s.pc) (powerEntry s)) writeTarget (fun _ h => .inr h)
      stackRead := (view_readable (scope := scopeAt (powBase s.pc) (powerEntry s)) readStack (fun _ h => .inr (.inl h))).bytes
      stackWrite := (view_writable (scope := scopeAt (powBase s.pc) (powerEntry s)) writeStack (fun _ h => .inl h)).bytes
      stackInput := source_disjoint c e
      stackExponent := exponent_disjoint c e
      stackConfig := config_disjoint c e
      stackTarget := target_disjoint c e
      operands := ?_
      reduced := ?_
      one := ?_
      permissions := view_scoped _ _ }
  · rw [power_modulus c, power_inverse c]
    exact record_inverse
  · rw [power_base_value c, power_modulus c]
    exact c.zReduced
  · rw [power_modulus c, power_one c]
    exact record_one.symm

theorem powerInvocation_cpu {s : CPU} (c : WrapperEntry s) : (powerInvocation c).cpu = powerView s := rfl

end Discv5.Imported.Secp256k1PointAffine.RISCV64
