import ImportedProofs.Secp256k1PointMul.RISCV64.Resources

namespace Discv5.Imported.Secp256k1PointMul.RISCV64

open Crypto.Baseline (BorrowScope Region)
open Crypto.RISCV64 (CPU Addr Memory)
open Crypto.P256.ModPow.RISCV64 (Readable Writable)
open Crypto.Keccak256 (byteLength)
open Crypto.ARM64.Imported (caller_region_contains_offset)
open Secp256k1PointDouble (Valid prime)
open MemoryView (restrictMem view restricted_scope restricted_exec)

set_option maxRecDepth 16000

private theorem diffBound {start addr : Addr} {n : Nat}
    (h : n ≤ (addr - start).toNat) : ¬ (Region.mk start n).Contains addr := by
  intro hit
  have bounds : start.toNat ≤ addr.toNat ∧ addr.toNat < start.toNat + n := hit
  rw [BitVec.toNat_sub_of_le (show start ≤ addr from bounds.1)] at h
  omega

structure LiveMemory {base : Addr} (inv : Invocation base) (s : CPU) : Prop where
  loaded : Crypto.RISCV64.Linked.Loaded (familyAt base) s.mem
  executable : ∀ i, s.mem.canExec (fetchRegion base i).base (fetchRegion base i).bytes = true
  stackRead : ∀ p, (stack inv.cpu).Contains p → s.mem.canRead p 1 = true
  stackWrite : ∀ p, (stack inv.cpu).Contains p → s.mem.canWrite p 1 = true
  modulusRead : ∀ p, (modulus base).Contains p → s.mem.canRead p 1 = true
  b3Read : Readable s.mem (b3 base)
  fieldValue : ValueAt s.mem (modulus base).base = prime
  inverseValue : (s.mem.read64 ((modulus base).base + 32#64)).toNat = 0xd838091dd2253531
  b3Value : ValueAt s.mem (b3 base).base = 0x1500005025

structure SavedPoint (m : Memory) (p : Addr) : Prop where
  reduced : Reduced m p
  valid : Valid (pointAt m p)

structure DoubleReady {base : Addr} (inv : Invocation base) (s : CPU) : Prop where
  memory : LiveMemory inv s
  pc : s.pc = doubleBase base
  stack : s.reg 2 = coreSP inv.cpu
  link : s.reg 1 = base + 0xa4#64
  output : s.reg 10 = (localRegion inv.cpu .accumulator).base
  source : s.reg 11 = (localRegion inv.cpu .accumulator).base
  accumulator : SavedPoint s.mem (localRegion inv.cpu .accumulator).base

theorem double_stack {base : Addr} {inv : Invocation base} {s : CPU} (r : DoubleReady inv s) :
    Secp256k1PointDouble.RISCV64.stack s = nested inv.cpu 432 := by
  change Region.mk (s.reg 2 - 432#64) 432 = Region.mk (nested inv.cpu 432).base 432
  rw [r.stack, nested_base inv.cpu (by decide : 432 ≤ 592)]

theorem double_output {base : Addr} {inv : Invocation base} {s : CPU} (r : DoubleReady inv s) :
    Secp256k1PointDouble.RISCV64.destination s = localRegion inv.cpu .accumulator := by
  unfold Secp256k1PointDouble.RISCV64.destination
  rw [r.output]
  rfl

theorem double_source {base : Addr} {inv : Invocation base} {s : CPU} (r : DoubleReady inv s) :
    Secp256k1PointDouble.RISCV64.source s = localRegion inv.cpu .accumulator := by
  unfold Secp256k1PointDouble.RISCV64.source
  rw [r.source]
  rfl

private theorem double_return {base : Addr} {inv : Invocation base} {s : CPU} (r : DoubleReady inv s)
    (i : Secp256k1PointDouble.RISCV64.Image) : ¬ (Secp256k1PointDouble.RISCV64.codeRegion (doubleBase base) i).Contains (s.reg 1) := by
  rw [r.link]
  apply diffBound
  cases i with
  | wrapper =>
    change _ ≤ (base + 0xa4#64 - (base + BitVec.ofNat 64 doubleOffset)).toNat
    rw [show base + 0xa4#64 - (base + BitVec.ofNat 64 doubleOffset) = 0xa4#64 - BitVec.ofNat 64 doubleOffset by bv_omega]
    decide +kernel
  | child o =>
    cases o <;> simp only [Secp256k1PointDouble.RISCV64.imageAddress, doubleBase, BitVec.add_assoc]
    all_goals
      rw [show ∀ k : Addr, base + 0xa4#64 - (base + k) = 0xa4#64 - k by intro k; bv_omega]
      decide +kernel

private theorem double_modulus (base : Addr) : (Secp256k1PointDouble.RISCV64.modulus (doubleBase base)).base = (modulus base).base := by
  unfold Secp256k1PointDouble.RISCV64.modulus modulus doubleBase
  simp only [BitVec.add_assoc]
  rfl

private theorem double_b3 (base : Addr) : Secp256k1PointDouble.RISCV64.b3 (doubleBase base) = b3 base := by
  unfold b3 Secp256k1PointDouble.RISCV64.b3 doubleBase Secp256k1PointAdd.RISCV64.b3 addBase
  simp only [BitVec.add_assoc]
  rfl

structure AddReady {base : Addr} (inv : Invocation base) (s : CPU) : Prop where
  memory : LiveMemory inv s
  pc : s.pc = addBase base
  stack : s.reg 2 = coreSP inv.cpu
  link : s.reg 1 = base + 0xae#64
  output : s.reg 10 = (localRegion inv.cpu .candidate).base
  first : s.reg 11 = (localRegion inv.cpu .accumulator).base
  second : s.reg 12 = (localRegion inv.cpu .base).base
  accumulator : SavedPoint s.mem (localRegion inv.cpu .accumulator).base
  savedBase : SavedPoint s.mem (localRegion inv.cpu .base).base

theorem add_stack {base : Addr} {inv : Invocation base} {s : CPU} (r : AddReady inv s) :
    Secp256k1PointAdd.RISCV64.stack s = nested inv.cpu 592 := by
  change Region.mk (s.reg 2 - 592#64) 592 = Region.mk (nested inv.cpu 592).base 592
  rw [r.stack, nested_base inv.cpu (by decide : 592 ≤ 592)]

theorem add_output {base : Addr} {inv : Invocation base} {s : CPU} (r : AddReady inv s) :
    Secp256k1PointAdd.RISCV64.destination s = localRegion inv.cpu .candidate := by
  unfold Secp256k1PointAdd.RISCV64.destination
  rw [r.output]
  rfl

theorem add_source {base : Addr} {inv : Invocation base} {s : CPU} (r : AddReady inv s) (i : Secp256k1PointAdd.RISCV64.Input) :
    Secp256k1PointAdd.RISCV64.source s i = localRegion inv.cpu (match i with | .first => .accumulator | .second => .base) := by
  cases i
  · change Region.mk (s.reg 11) 96 = _
    rw [r.first]
    rfl
  · change Region.mk (s.reg 12) 96 = _
    rw [r.second]
    rfl

private theorem add_return {base : Addr} {inv : Invocation base} {s : CPU} (r : AddReady inv s)
    (i : Secp256k1PointAdd.RISCV64.Image) : ¬ (Secp256k1PointAdd.RISCV64.codeRegion (addBase base) i).Contains (s.reg 1) := by
  rw [r.link]
  apply diffBound
  cases i with
  | wrapper =>
    change _ ≤ (base + 0xae#64 - (base + BitVec.ofNat 64 addOffset)).toNat
    rw [show base + 0xae#64 - (base + BitVec.ofNat 64 addOffset) = 0xae#64 - BitVec.ofNat 64 addOffset by bv_omega]
    decide +kernel
  | child o =>
    cases o <;> simp only [Secp256k1PointAdd.RISCV64.imageAddress, addBase, BitVec.add_assoc]
    all_goals
      rw [show ∀ k : Addr, base + 0xae#64 - (base + k) = 0xae#64 - k by intro k; bv_omega]
      decide +kernel

private theorem add_modulus (base : Addr) : (Secp256k1PointAdd.RISCV64.modulus (addBase base)).base = (modulus base).base := by
  unfold Secp256k1PointAdd.RISCV64.modulus modulus addBase
  simp only [BitVec.add_assoc]
  rfl

private theorem add_b3 (base : Addr) : Secp256k1PointAdd.RISCV64.b3 (addBase base) = b3 base := by
  rfl


noncomputable def doubleInvocation {base : Addr} {inv : Invocation base} {s : CPU} (r : DoubleReady inv s) :
    Secp256k1PointDouble.RISCV64.Invocation (doubleBase base) := by
  have stk := double_stack r
  have dst := double_output r
  have src : Secp256k1PointDouble.RISCV64.source s = localRegion inv.cpu .accumulator := double_source r
  have inStk (p : Addr) (h : (Secp256k1PointDouble.RISCV64.stack s).Contains p) : (stack inv.cpu).Contains p :=
    nested_inside (stack_valid inv) (by decide : 432 ≤ 592) p (stk ▸ h)
  have inDst (p : Addr) (h : (Secp256k1PointDouble.RISCV64.destination s).Contains p) : (stack inv.cpu).Contains p :=
    local_inside (stack_valid inv) .accumulator p (dst ▸ h)
  have safeCode (i : Secp256k1PointDouble.RISCV64.Image) (j : Nat) (hj : j < byteLength ((Secp256k1PointDouble.RISCV64.familyAt (doubleBase base)).bytes i)) :
      ¬(Secp256k1PointDouble.RISCV64.scopeAt (doubleBase base) s).exclusive ((Secp256k1PointDouble.RISCV64.familyAt (doubleBase base)).address i + BitVec.ofNat 64 j) := by
    have hit : (fetchRegion base (.double i)).Contains
        ((Secp256k1PointDouble.RISCV64.familyAt (doubleBase base)).address i + BitVec.ofNat 64 j) :=
      caller_region_contains_offset _ (inv.codeValid (.double i)) j (by
        change j < byteLength ((Secp256k1PointDouble.RISCV64.familyAt (doubleBase base)).bytes i) + 2
        omega)
    intro h
    exact inv.stackCode (.double i) _ ⟨h.elim (inStk _) (inDst _), hit⟩
  have isField (p : Addr) (hit : (Secp256k1PointDouble.RISCV64.modulus (doubleBase base)).Contains p) :
      (modulus base).Contains p := by
    change (Secp256k1PointDouble.RISCV64.modulus (doubleBase base)).base.toNat ≤ p.toNat ∧
      p.toNat < (Secp256k1PointDouble.RISCV64.modulus (doubleBase base)).base.toNat + 40 at hit
    rw [double_modulus] at hit
    change (modulus base).base.toNat ≤ p.toNat ∧ p.toNat < (modulus base).base.toNat + 72
    omega
  have codeExec (i : Secp256k1PointDouble.RISCV64.Image) :
      (restrictMem (Secp256k1PointDouble.RISCV64.scopeAt (doubleBase base) s) s.mem).canExec
        (Secp256k1PointDouble.RISCV64.fetchRegion (doubleBase base) i).base (Secp256k1PointDouble.RISCV64.fetchRegion (doubleBase base) i).bytes = true := by
    rw [restricted_exec]
    · exact r.memory.executable (.double i)
    · intro j hj
      exact Or.inl (Or.inl ⟨i, caller_region_contains_offset _ (inv.codeValid (.double i)) j hj⟩)
  have retAligned : (s.reg 1).toNat % 2 = 0 := by
    have aligned : base.toNat % 2 = 0 := inv.codeAligned .wrapper
    rw [r.link, BitVec.toNat_add]
    change ((base.toNat + 0xa4) % 2 ^ 64) % 2 = 0
    omega
  have stkR : Readable s.mem (Secp256k1PointDouble.RISCV64.stack s) := by
    rw [stk]
    exact ⟨nested_valid (stack_valid inv) (by decide), nested_alignment inv (by decide) (by decide),
      fun p h => r.memory.stackRead p (nested_inside (stack_valid inv) (by decide) p h)⟩
  have stkW : Writable s.mem (Secp256k1PointDouble.RISCV64.stack s) := by
    rw [stk]
    exact ⟨nested_valid (stack_valid inv) (by decide), nested_alignment inv (by decide) (by decide),
      fun p h => r.memory.stackWrite p (nested_inside (stack_valid inv) (by decide) p h)⟩
  have dstW : Writable s.mem (Secp256k1PointDouble.RISCV64.destination s) := by
    rw [dst]
    exact ⟨local_valid (stack_valid inv) _, local_alignment inv _,
      fun p h => r.memory.stackWrite p (local_inside (stack_valid inv) _ p h)⟩
  have modulusR : Readable s.mem (Secp256k1PointDouble.RISCV64.modulus (doubleBase base)) := by
    refine ⟨?_, ?_, fun p h => r.memory.modulusRead p (isField p h)⟩
    · have large := inv.modulusRead.extent
      change (modulus base).base.toNat + 72 ≤ 2 ^ 64 at large
      change (Secp256k1PointDouble.RISCV64.modulus (doubleBase base)).base.toNat + 40 ≤ 2 ^ 64
      rw [double_modulus]
      omega
    · rw [double_modulus]
      exact inv.modulusRead.aligned

  have srcR : Readable s.mem (Secp256k1PointDouble.RISCV64.source s) := by
    rw [src]
    exact ⟨local_valid (stack_valid inv) _, local_alignment inv _,
      fun p h => r.memory.stackRead p (local_inside (stack_valid inv) _ p h)⟩

  refine {
    cpu := view (Secp256k1PointDouble.RISCV64.scopeAt (doubleBase base) s) s
    pc := r.pc
    loaded := loaded_restrict (double_loaded r.memory.loaded) safeCode
    codeValid := fun i => inv.codeValid (.double i)
    codeAligned := fun i => inv.codeAligned (.double i)
    codeExecutable := codeExec
    stackSize := by rw [show (view (Secp256k1PointDouble.RISCV64.scopeAt (doubleBase base) s) s).reg 2 = s.reg 2 from rfl, r.stack]; exact Nat.le_trans (by decide) (core_size inv)
    stackAligned := by rw [show (view (Secp256k1PointDouble.RISCV64.scopeAt (doubleBase base) s) s).reg 2 = s.reg 2 from rfl, r.stack]; exact core_alignment inv
    returnAligned := retAligned
    returnOutside := fun i => double_return r i
    compatible := Or.inl (r.output.trans r.source.symm)
    stackInput := by
      change (Secp256k1PointDouble.RISCV64.stack s).Disjoint (Secp256k1PointDouble.RISCV64.source s)
      rw [stk, src]; exact nested_apart_local inv (by decide) _
    stackOutput := by
      change (Secp256k1PointDouble.RISCV64.stack s).Disjoint (Secp256k1PointDouble.RISCV64.destination s)
      rw [stk, dst]; exact nested_apart_local inv (by decide) _
    stackCode := fun i p h => inv.stackCode (.double i) p ⟨inStk p h.1, h.2⟩
    stackModulus := fun p h => inv.stackModulus p ⟨inStk p h.1, isField p h.2⟩
    stackB3 := fun p h => inv.stackB3 p ⟨inStk p h.1, double_b3 base ▸ h.2⟩
    outputCode := fun i p h => inv.stackCode (.double i) p ⟨inDst p h.1, h.2⟩
    outputModulus := fun p h => inv.stackModulus p ⟨inDst p h.1, isField p h.2⟩
    outputB3 := fun p h => inv.stackB3 p ⟨inDst p h.1, double_b3 base ▸ h.2⟩
    inputRead := read_restrict srcR (fun p h => Or.inr (Or.inr (by rw [dst, ← src]; exact h)))
    stackRead := read_restrict stkR (fun p h => Or.inr (Or.inl h))
    stackWrite := write_restrict stkW (fun p h => Or.inl h)
    outputWrite := write_restrict dstW (fun p h => Or.inr h)
    modulusRead := read_restrict modulusR (fun p h => Or.inl (Or.inr (Or.inl h)))
    b3Read := read_restrict (double_b3 base ▸ r.memory.b3Read) (fun p h => Or.inl (Or.inr (Or.inr (Or.inl h))))
    modulusValue := ?_
    inverseValue := ?_
    b3Value := ?_
    xReduced := ?_
    yReduced := ?_
    zReduced := ?_
    point := ?_
    permissions := restricted_scope (Secp256k1PointDouble.RISCV64.scopeAt (doubleBase base) s) s.mem
  }
  · rw [double_modulus, MemoryView.view_mem]
    exact (value_restrict _ _ _).trans r.memory.fieldValue
  · rw [double_modulus, MemoryView.view_mem, MemoryView.restricted_read64]; exact r.memory.inverseValue
  · rw [double_b3, MemoryView.view_mem]
    exact (value_restrict _ _ _).trans r.memory.b3Value
  · change ValueAt (restrictMem (Secp256k1PointDouble.RISCV64.scopeAt (doubleBase base) s) s.mem) ((Secp256k1PointDouble.RISCV64.source s).base) < prime
    rw [src, value_restrict]; exact r.accumulator.reduced.x
  · change ValueAt (restrictMem (Secp256k1PointDouble.RISCV64.scopeAt (doubleBase base) s) s.mem) ((Secp256k1PointDouble.RISCV64.source s).base + 32#64) < prime
    rw [src, value_restrict]; exact r.accumulator.reduced.y
  · change ValueAt (restrictMem (Secp256k1PointDouble.RISCV64.scopeAt (doubleBase base) s) s.mem) ((Secp256k1PointDouble.RISCV64.source s).base + 64#64) < prime
    rw [src, value_restrict]; exact r.accumulator.reduced.z
  · change Valid (pointAt (restrictMem (Secp256k1PointDouble.RISCV64.scopeAt (doubleBase base) s) s.mem) (Secp256k1PointDouble.RISCV64.source s).base)
    rw [src, point_restrict]; exact r.accumulator.valid

noncomputable def addInvocation {base : Addr} {inv : Invocation base} {s : CPU} (r : AddReady inv s) :
    Secp256k1PointAdd.RISCV64.Invocation (addBase base) := by
  have stk := add_stack r
  have dst := add_output r
  let srcSlot : Secp256k1PointAdd.RISCV64.Input → Local
    | .first => .accumulator
    | .second => .base
  have src (i : Secp256k1PointAdd.RISCV64.Input) : Secp256k1PointAdd.RISCV64.source s i = localRegion inv.cpu (srcSlot i) :=
    add_source r i
  have inStk (p : Addr) (h : (Secp256k1PointAdd.RISCV64.stack s).Contains p) : (stack inv.cpu).Contains p :=
    nested_inside (stack_valid inv) (by decide : 592 ≤ 592) p (stk ▸ h)
  have inDst (p : Addr) (h : (Secp256k1PointAdd.RISCV64.destination s).Contains p) : (stack inv.cpu).Contains p :=
    local_inside (stack_valid inv) .candidate p (dst ▸ h)
  have safeCode (i : Secp256k1PointAdd.RISCV64.Image) (j : Nat) (hj : j < byteLength ((Secp256k1PointAdd.RISCV64.familyAt (addBase base)).bytes i)) :
      ¬(Secp256k1PointAdd.RISCV64.scopeAt (addBase base) s).exclusive ((Secp256k1PointAdd.RISCV64.familyAt (addBase base)).address i + BitVec.ofNat 64 j) := by
    have hit : (fetchRegion base (.add i)).Contains
        ((Secp256k1PointAdd.RISCV64.familyAt (addBase base)).address i + BitVec.ofNat 64 j) :=
      caller_region_contains_offset _ (inv.codeValid (.add i)) j (by
        change j < byteLength ((Secp256k1PointAdd.RISCV64.familyAt (addBase base)).bytes i) + 2
        omega)
    intro h
    exact inv.stackCode (.add i) _ ⟨h.elim (inStk _) (inDst _), hit⟩
  have isField (p : Addr) (hit : (Secp256k1PointAdd.RISCV64.modulus (addBase base)).Contains p) :
      (modulus base).Contains p := by
    change (Secp256k1PointAdd.RISCV64.modulus (addBase base)).base.toNat ≤ p.toNat ∧
      p.toNat < (Secp256k1PointAdd.RISCV64.modulus (addBase base)).base.toNat + 40 at hit
    rw [add_modulus] at hit
    change (modulus base).base.toNat ≤ p.toNat ∧ p.toNat < (modulus base).base.toNat + 72
    omega
  have codeExec (i : Secp256k1PointAdd.RISCV64.Image) :
      (restrictMem (Secp256k1PointAdd.RISCV64.scopeAt (addBase base) s) s.mem).canExec
        (Secp256k1PointAdd.RISCV64.fetchRegion (addBase base) i).base (Secp256k1PointAdd.RISCV64.fetchRegion (addBase base) i).bytes = true := by
    rw [restricted_exec]
    · exact r.memory.executable (.add i)
    · intro j hj
      exact Or.inl (Or.inl ⟨i, caller_region_contains_offset _ (inv.codeValid (.add i)) j hj⟩)
  have retAligned : (s.reg 1).toNat % 2 = 0 := by
    have aligned : base.toNat % 2 = 0 := inv.codeAligned .wrapper
    rw [r.link, BitVec.toNat_add]
    change ((base.toNat + 0xae) % 2 ^ 64) % 2 = 0
    omega
  have stkR : Readable s.mem (Secp256k1PointAdd.RISCV64.stack s) := by
    rw [stk]
    exact ⟨nested_valid (stack_valid inv) (by decide), nested_alignment inv (by decide) (by decide),
      fun p h => r.memory.stackRead p (nested_inside (stack_valid inv) (by decide) p h)⟩
  have stkW : Writable s.mem (Secp256k1PointAdd.RISCV64.stack s) := by
    rw [stk]
    exact ⟨nested_valid (stack_valid inv) (by decide), nested_alignment inv (by decide) (by decide),
      fun p h => r.memory.stackWrite p (nested_inside (stack_valid inv) (by decide) p h)⟩
  have dstW : Writable s.mem (Secp256k1PointAdd.RISCV64.destination s) := by
    rw [dst]
    exact ⟨local_valid (stack_valid inv) _, local_alignment inv _,
      fun p h => r.memory.stackWrite p (local_inside (stack_valid inv) _ p h)⟩
  have modulusR : Readable s.mem (Secp256k1PointAdd.RISCV64.modulus (addBase base)) := by
    refine ⟨?_, ?_, fun p h => r.memory.modulusRead p (isField p h)⟩
    · have large := inv.modulusRead.extent
      change (modulus base).base.toNat + 72 ≤ 2 ^ 64 at large
      change (Secp256k1PointAdd.RISCV64.modulus (addBase base)).base.toNat + 40 ≤ 2 ^ 64
      rw [add_modulus]
      omega
    · rw [add_modulus]
      exact inv.modulusRead.aligned

  have srcR (i : Secp256k1PointAdd.RISCV64.Input) : Readable s.mem (Secp256k1PointAdd.RISCV64.source s i) := by
    rw [src i]
    exact ⟨local_valid (stack_valid inv) _, local_alignment inv _,
      fun p h => r.memory.stackRead p (local_inside (stack_valid inv) _ p h)⟩
  have nonoverlap (i : Secp256k1PointAdd.RISCV64.Input) :
      (Secp256k1PointAdd.RISCV64.destination s).Disjoint (Secp256k1PointAdd.RISCV64.source s i) := by
    rw [dst, src i]
    exact local_apart inv _ _ (by cases i <;> decide)

  refine {
    cpu := view (Secp256k1PointAdd.RISCV64.scopeAt (addBase base) s) s
    pc := r.pc
    loaded := loaded_restrict (add_loaded r.memory.loaded) safeCode
    codeValid := fun i => inv.codeValid (.add i)
    codeAligned := fun i => inv.codeAligned (.add i)
    codeExecutable := codeExec
    stackSize := by rw [show (view (Secp256k1PointAdd.RISCV64.scopeAt (addBase base) s) s).reg 2 = s.reg 2 from rfl, r.stack]; exact Nat.le_trans (by decide) (core_size inv)
    stackAligned := by rw [show (view (Secp256k1PointAdd.RISCV64.scopeAt (addBase base) s) s).reg 2 = s.reg 2 from rfl, r.stack]; exact core_alignment inv
    returnAligned := retAligned
    returnOutside := fun i => add_return r i
    compatible := fun i => Or.inr (nonoverlap i)
    stackInput := fun i => by
      change (Secp256k1PointAdd.RISCV64.stack s).Disjoint (Secp256k1PointAdd.RISCV64.source s i)
      rw [stk, src i]; exact nested_apart_local inv (by decide) _
    stackOutput := by
      change (Secp256k1PointAdd.RISCV64.stack s).Disjoint (Secp256k1PointAdd.RISCV64.destination s)
      rw [stk, dst]; exact nested_apart_local inv (by decide) _
    stackCode := fun i p h => inv.stackCode (.add i) p ⟨inStk p h.1, h.2⟩
    stackModulus := fun p h => inv.stackModulus p ⟨inStk p h.1, isField p h.2⟩
    stackB3 := fun p h => inv.stackB3 p ⟨inStk p h.1, add_b3 base ▸ h.2⟩
    outputCode := fun i p h => inv.stackCode (.add i) p ⟨inDst p h.1, h.2⟩
    outputModulus := fun p h => inv.stackModulus p ⟨inDst p h.1, isField p h.2⟩
    outputB3 := fun p h => inv.stackB3 p ⟨inDst p h.1, add_b3 base ▸ h.2⟩
    inputRead := fun i => read_restrict (srcR i) (fun p h => Or.inl
        (Or.inr (Or.inr (Or.inr ⟨⟨i,h⟩, fun hit => nonoverlap i p ⟨hit,h⟩⟩))))
    stackRead := read_restrict stkR (fun p h => Or.inr (Or.inl h))
    stackWrite := write_restrict stkW (fun p h => Or.inl h)
    outputWrite := write_restrict dstW (fun p h => Or.inr h)
    modulusRead := read_restrict modulusR (fun p h => Or.inl (Or.inr (Or.inl h)))
    b3Read := read_restrict (add_b3 base ▸ r.memory.b3Read) (fun p h => Or.inl (Or.inr (Or.inr (Or.inl h))))
    modulusValue := ?_
    inverseValue := ?_
    b3Value := ?_
    xReduced := ?_
    yReduced := ?_
    zReduced := ?_
    point := ?_
    permissions := restricted_scope (Secp256k1PointAdd.RISCV64.scopeAt (addBase base) s) s.mem
  }
  · rw [add_modulus, MemoryView.view_mem]
    exact (value_restrict _ _ _).trans r.memory.fieldValue
  · rw [add_modulus, MemoryView.view_mem, MemoryView.restricted_read64]; exact r.memory.inverseValue
  · rw [add_b3, MemoryView.view_mem]
    exact (value_restrict _ _ _).trans r.memory.b3Value
  · intro i
    change ValueAt (restrictMem (Secp256k1PointAdd.RISCV64.scopeAt (addBase base) s) s.mem) ((Secp256k1PointAdd.RISCV64.source s i).base) < prime
    rw [src i, value_restrict]
    cases i
    · exact r.accumulator.reduced.x
    · exact r.savedBase.reduced.x
  · intro i
    change ValueAt (restrictMem (Secp256k1PointAdd.RISCV64.scopeAt (addBase base) s) s.mem) ((Secp256k1PointAdd.RISCV64.source s i).base + 32#64) < prime
    rw [src i, value_restrict]
    cases i
    · exact r.accumulator.reduced.y
    · exact r.savedBase.reduced.y
  · intro i
    change ValueAt (restrictMem (Secp256k1PointAdd.RISCV64.scopeAt (addBase base) s) s.mem) ((Secp256k1PointAdd.RISCV64.source s i).base + 64#64) < prime
    rw [src i, value_restrict]
    cases i
    · exact r.accumulator.reduced.z
    · exact r.savedBase.reduced.z
  · intro i
    change Valid (pointAt (restrictMem (Secp256k1PointAdd.RISCV64.scopeAt (addBase base) s) s.mem) (Secp256k1PointAdd.RISCV64.source s i).base)
    rw [src i, point_restrict]
    cases i
    · exact r.accumulator.valid
    · exact r.savedBase.valid

end Discv5.Imported.Secp256k1PointMul.RISCV64
