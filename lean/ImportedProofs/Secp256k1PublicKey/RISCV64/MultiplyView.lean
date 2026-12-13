import ImportedProofs.Secp256k1PublicKey.RISCV64.Children
import ImportedProofs.Secp256k1PointMul.RISCV64.Borrow

namespace Discv5.Imported.Secp256k1PublicKey.RISCV64

open Crypto.Baseline (Region BorrowScope)
open Crypto.RISCV64 (CPU Addr Access Memory Reg)
open Crypto.RISCV64.Linked (Replay Loaded)
open Crypto.P256.ModPow.RISCV64 (Readable Writable)
open Crypto.HMACSHA256.RISCV64 (FrameSlot frameSlots)
open Crypto.ARM64.Imported (caller_region_contains_offset allPerm_true_iff)
open Secp256k1PointDouble (Valid prime)
open Secp256k1PointMul.RISCV64 (Invocation familyAt fetchRegion imageRegion source scalar destination stack modulus b3
  scopeAt privateBytes ValueAt Reduced scalarAt pointAt CallableTrace)
open Secp256k1PointMul.RISCV64.MemoryView (view restrictMem restricted_scope restricted_read8
  restricted_read64 restricted_read restricted_write restricted_exec)

structure RawMultiply (base : Addr) (s : CPU) : Prop where
  pc : s.pc = base
  loaded : Loaded (familyAt base) s.mem
  codeValid : ∀ i, (fetchRegion base i).Valid
  codeAligned : ∀ i, (fetchRegion base i).base.toNat % 2 = 0
  codeExec : ∀ i, s.mem.canExec (fetchRegion base i).base (fetchRegion base i).bytes = true
  stackSize : privateBytes ≤ (s.reg 2).toNat
  stackAligned : (s.reg 2).toNat % 16 = 0
  returnAligned : (s.reg 1).toNat % 2 = 0
  returnOutside : ∀ i, ¬(imageRegion base i).Contains (s.reg 1)
  inputRead : Readable s.mem (source s)
  scalarRead : Readable s.mem (scalar s)
  stackRead : Readable s.mem (stack s)
  stackWrite : Writable s.mem (stack s)
  outputWrite : Writable s.mem (destination s)
  modulusRead : Readable s.mem (modulus base)
  b3Read : Readable s.mem (b3 base)
  stackInput : (stack s).Disjoint (source s)
  stackScalar : (stack s).Disjoint (scalar s)
  stackOutput : (stack s).Disjoint (destination s)
  stackCode : ∀ i, (stack s).Disjoint (fetchRegion base i)
  stackModulus : (stack s).Disjoint (modulus base)
  stackB3 : (stack s).Disjoint (b3 base)
  outputCode : ∀ i, (destination s).Disjoint (fetchRegion base i)
  outputModulus : (destination s).Disjoint (modulus base)
  outputB3 : (destination s).Disjoint (b3 base)
  outputInput : (destination s).Disjoint (source s)
  outputScalar : (destination s).Disjoint (scalar s)
  modulusValue : ValueAt s.mem (modulus base).base = prime
  inverseValue : (s.mem.read64 ((modulus base).base + 32#64)).toNat = 0xd838091dd2253531
  oneValue : ValueAt s.mem ((modulus base).base + 40#64) = 0x1000003d1
  b3Value : ValueAt s.mem (b3 base).base = 0x1500005025
  reduced : Reduced s.mem (source s).base
  point : Valid (pointAt s.mem (source s).base)

@[simp] theorem view_value (scope : BorrowScope) (m : Memory) (p : Addr) :
    ValueAt (restrictMem scope m) p = ValueAt m p := by
  simp only [Secp256k1PointDouble.RISCV64.ValueAt, Crypto.P256.ModAdd.RISCV64.readLimbs, restricted_read64]

@[simp] theorem view_point (scope : BorrowScope) (m : Memory) (p : Addr) :
    pointAt (restrictMem scope m) p = pointAt m p := by
  change Secp256k1PointDouble.montgomeryPoint (ValueAt (restrictMem scope m) p)
    (ValueAt (restrictMem scope m) (p + 32#64)) (ValueAt (restrictMem scope m) (p + 64#64)) =
      Secp256k1PointDouble.montgomeryPoint (ValueAt m p) (ValueAt m (p + 32#64)) (ValueAt m (p + 64#64))
  simp only [view_value]

private theorem restrict_readable {s : CPU} {scope : BorrowScope} {r : Region}
    (granted : Readable s.mem r) (held : ∀ p, r.Contains p → scope.protected p) :
    Readable (restrictMem scope s.mem) r := by
  refine ⟨granted.extent, granted.aligned, ?_⟩
  intro p hit
  rw [restricted_read (fun i hi => by
    have zero : i = 0 := by omega
    simpa [zero] using held p hit)]
  exact granted.bytes p hit

private theorem restrict_writable {s : CPU} {scope : BorrowScope} {r : Region}
    (granted : Writable s.mem r) (held : ∀ p, r.Contains p → scope.exclusive p) :
    Writable (restrictMem scope s.mem) r := by
  refine ⟨granted.extent, granted.aligned, ?_⟩
  intro p hit
  rw [restricted_write (fun i hi => by
    have zero : i = 0 := by omega
    simpa [zero] using held p hit)]
  exact granted.bytes p hit

set_option maxRecDepth 12000 in
set_option maxHeartbeats 6000000 in
noncomputable def RawMultiply.invocation {b : Addr} {s : CPU} (h : RawMultiply b s) : Invocation b := by
  have executable (i : Secp256k1PointMul.RISCV64.Image) :
      (restrictMem (scopeAt b s) s.mem).canExec (fetchRegion b i).base (fetchRegion b i).bytes = true := by
    rw [restricted_exec]
    · exact h.codeExec i
    · intro j fit
      exact .inl (.inl ⟨i, caller_region_contains_offset _ (h.codeValid i) j fit⟩)
  exact {
    cpu := view (scopeAt b s) s
    pc := h.pc
    loaded := by
      constructor
      · intro i off fit
        change UInt8.ofBitVec ((restrictMem (scopeAt b s) s.mem).read8 _) = _
        rw [restricted_read8]
        exact h.loaded.bytes i off fit
      · intro i off fit
        have x := (allPerm_true_iff _ (·.x) _ _).mp (executable i) off (by
          change off < Crypto.Keccak256.byteLength ((familyAt b).bytes i) + 2
          omega)
        change (((restrictMem (scopeAt b s) s.mem).perm _).w &&
          !((restrictMem (scopeAt b s) s.mem).perm _).x) = false
        simp only [fetchRegion] at x
        simp only [x, Bool.not_true, Bool.and_false]
    codeValid := h.codeValid
    codeAligned := h.codeAligned
    codeExecutable := executable
    stackSize := h.stackSize
    stackAligned := h.stackAligned
    returnAligned := h.returnAligned
    returnOutside := h.returnOutside
    sourceValid := h.inputRead.extent
    scalarValid := h.scalarRead.extent
    destinationValid := h.outputWrite.extent
    modulusValid := h.modulusRead.extent
    b3Valid := h.b3Read.extent
    stackInput := h.stackInput
    stackScalar := h.stackScalar
    stackOutput := h.stackOutput
    stackCode := h.stackCode
    stackModulus := h.stackModulus
    stackB3 := h.stackB3
    outputCode := h.outputCode
    outputModulus := h.outputModulus
    outputB3 := h.outputB3
    inputRead := restrict_readable h.inputRead (fun p hit => .inl (.inr (.inr (.inr
      ⟨.inl hit, fun dst => h.outputInput p ⟨dst, hit⟩⟩))))
    scalarRead := restrict_readable h.scalarRead (fun p hit => .inl (.inr (.inr (.inr
      ⟨.inr hit, fun dst => h.outputScalar p ⟨dst, hit⟩⟩))))
    stackRead := restrict_readable h.stackRead (fun _ hit => .inr (.inl hit))
    stackWrite := restrict_writable h.stackWrite (fun _ hit => .inl hit)
    outputWrite := restrict_writable h.outputWrite (fun _ hit => .inr hit)
    modulusRead := restrict_readable h.modulusRead (fun _ hit => .inl (.inr (.inl hit)))
    b3Read := restrict_readable h.b3Read (fun _ hit => .inl (.inr (.inr (.inl hit))))
    modulusValue := (view_value _ _ _).trans h.modulusValue
    inverseValue := (congrArg BitVec.toNat (restricted_read64 _ _ _)).trans h.inverseValue
    oneValue := (view_value _ _ _).trans h.oneValue
    b3Value := (view_value _ _ _).trans h.b3Value
    reduced := by
      change Reduced (restrictMem (scopeAt b s) s.mem) (source s).base
      exact ⟨(view_value _ _ _).symm ▸ h.reduced.x, (view_value _ _ _).symm ▸ h.reduced.y,
        (view_value _ _ _).symm ▸ h.reduced.z⟩
    point := by
      change Valid (pointAt (restrictMem (scopeAt b s) s.mem) (source s).base)
      rw [view_point]
      exact h.point
    permissions := restricted_scope _ _ }

structure ActualMulReturned (s t : CPU) : Prop where
  result : Secp256k1PointMul.Accumulates (pointAt s.mem (source s).base) (scalarAt s)
    (pointAt t.mem (destination s).base)
  reduced : Reduced t.mem (destination s).base
  pc : t.pc = s.reg 1
  sp : t.reg 2 = s.reg 2
  saved : ∀ slot ∈ frameSlots, t.reg slot.register = s.reg slot.register
  platform : ∀ r : Reg, r = 3#5 ∨ r = 4#5 → t.reg r = s.reg r
  frame : ∀ p, ¬(stack s).Contains p → ¬(destination s).Contains p → t.mem.cells p = s.mem.cells p

set_option maxRecDepth 15000 in
set_option maxHeartbeats 6000000 in
theorem RawMultiply.serial {b : Addr} {s : CPU} (h : RawMultiply b s) :
    ∃ events t, Replay (familyAt b) s events t ∧ events.length = Secp256k1PointMul.RISCV64.instructionCount ∧
      ActualMulReturned s t ∧ CallableTrace h.invocation events := by
  obtain ⟨events, small, ran, ticks, returned, trace⟩ := Secp256k1PointMul.RISCV64.callable h.invocation
  obtain ⟨t, lifted, same, frame⟩ := Secp256k1PointMul.RISCV64.restore_replay ran s
    (show h.invocation.cpu = view (scopeAt b s) s from rfl)
  have effects : Secp256k1PointMul.RISCV64.Returned h.invocation (view (scopeAt b s) t) := same ▸ returned
  refine ⟨events, t, lifted, ticks, ⟨?_, ?_, effects.pc, effects.sp, effects.saved, effects.platform, ?_⟩, trace⟩
  · have result := effects.result
    change Secp256k1PointMul.Accumulates
      (pointAt (restrictMem (scopeAt b s) s.mem) (source s).base)
      (ValueAt (restrictMem (scopeAt b s) s.mem) (scalar s).base)
      (pointAt (restrictMem (scopeAt b s) t.mem) (destination s).base) at result
    simpa only [view_point, view_value] using result
  · have reduced := effects.reduced
    change Reduced (restrictMem (scopeAt b s) t.mem) (destination s).base at reduced
    constructor
    · have x := reduced.x; rwa [view_value] at x
    · have y := reduced.y; rwa [view_value] at y
    · have z := reduced.z; rwa [view_value] at z
  · intro p stk dst
    exact frame p (fun h => h.elim stk dst)

end Discv5.Imported.Secp256k1PublicKey.RISCV64
