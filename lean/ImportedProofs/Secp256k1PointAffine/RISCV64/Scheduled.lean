import ImportedProofs.Secp256k1PointAffine.RISCV64.WrapperView

namespace Discv5.Imported.Secp256k1PointAffine.RISCV64

open Crypto.RISCV64 (CPU Addr Reg Access BorrowAgreement MemorySchedule memoryEvent)
open Crypto.RISCV64.Linked (Replay Scheduled)
open Crypto.Baseline (BorrowScope CallAccess)
open Crypto.P256.ModAdd.RISCV64 (readLimbs)
open Crypto.HMACSHA256 (regionSlice regionSlice_valid)
open Crypto.HMACSHA256.RISCV64 (frameSlot within_scope)
open Crypto.ARM64.Imported (caller_region_contains_offset)
open Crypto.Keccak256 (byteLength)

structure ParentBorrow (localScope parent : BorrowScope) : Prop where
  held : ∀ p, localScope.protected p → parent.protected p
  exclusive : ∀ p, localScope.exclusive p → parent.exclusive p

theorem ParentBorrow.access {localScope parent : BorrowScope} (loan : ParentBorrow localScope parent)
    {a : Access} (allowed : CallAccess localScope (memoryEvent a)) : CallAccess parent (memoryEvent a) :=
  ⟨fun p h => loan.held p (allowed.1 p h), fun p h => loan.exclusive p (allowed.2.1 p h), allowed.2.2⟩

structure Result (s out : CPU) (parent : BorrowScope) : Prop where
  coordinates : ((readLimbs out.mem (xAddress s)).value, (readLimbs out.mem (yAddress s)).value) =
    affine (xValue s) (yValue s) (zValue s)
  pc : out.pc = s.reg 1
  sp : out.reg 2 = s.reg 2
  saved : ∀ i : Fin 13, out.reg (frameSlot i.val).register = s.reg (frameSlot i.val).register
  globals : ∀ r : Reg, r = 3#5 ∨ r = 4#5 → out.reg r = s.reg r
  frame : ∀ p, parent.protected p → ¬(callStack s).Contains p → ¬(callOutput s).Contains p →
    out.mem.cells p = s.mem.cells p

set_option maxRecDepth 16000 in
attribute [local irreducible] affine in
theorem serial_actual {s : CPU} (c : WrapperEntry s) :
    ∃ states : Sequence (wrapperView s), states.Pointers ∧
      ∃ out, Replay (familyAt s.pc) s (states.trace c.scoped) out ∧ AffineResult s out ∧
        ∀ step ∈ states.trace c.scoped, ∀ a ∈ step, CallAccess (scope s) (memoryEvent a) := by
  obtain ⟨states, pointers, replay, info⟩ := functional c.scoped
  have ownership := replay.borrowed_accesses (wrapper_scoped s)
  obtain ⟨out, actual, same⟩ := replay_transport replay (wrapper_octets s) (view_rights _ _)
  have init := (wrapper_octets s).memory
  have outReg (r : Reg) : out.reg r = (finished states.yDecoded).reg r :=
    congrArg (fun regs => (CPU.mk 0 regs out.mem).reg r) same.registers.symm
  refine ⟨states, pointers, out, actual, ⟨?_, same.pc.symm.trans info.pc, (outReg _).trans info.sp,
    fun i => (outReg _).trans (info.saved i), fun r kept => (outReg _).trans (info.globals r kept), ?_⟩, ownership⟩
  · have v := info.coordinates
    have vx : xValue (wrapperView s) = xValue s :=
      congrArg Crypto.P256.ModAdd.Words.value (limbs_octets init (inputWord s .xProduct).base)
    have vy : yValue (wrapperView s) = yValue s :=
      congrArg Crypto.P256.ModAdd.Words.value (limbs_octets init (inputWord s .yProduct).base)
    have vz : zValue (wrapperView s) = zValue s :=
      congrArg Crypto.P256.ModAdd.Words.value (limbs_octets init ((callInput s).base + 64#64))
    have ex := congrArg Crypto.P256.ModAdd.Words.value (limbs_octets same.memory (xAddress s))
    have ey := congrArg Crypto.P256.ModAdd.Words.value (limbs_octets same.memory (yAddress s))
    have sameValues : affine (xValue (wrapperView s)) (yValue (wrapperView s)) (zValue (wrapperView s)) =
        affine (xValue s) (yValue s) (zValue s) := by rw [vx, vy, vz]
    exact (Prod.ext ex.symm ey.symm).trans (v.trans sameValues)
  · intro p offStack offOutput
    apply replay_frame actual p
    intro step seen a h writes
    exact ((ownership step seen a h).2.1 p (write_event writes)).elim offStack offOutput

private theorem output_cells {s serial out : CPU} {parent : BorrowScope}
    (c : WrapperEntry s) (loan : ParentBorrow (scope s) parent)
    (same : BorrowAgreement parent.protected serial out) (site : ProductSite) :
    readLimbs out.mem (productOutput s site).base = readLimbs serial.mem (productOutput s site).base :=
  limbs_region rfl (regionSlice_valid _ _ _ c.outputRead.extent site.coordinate_fit)
    (fun p h => (same.memory p (loan.held p (.inr (.inr (result_in_parent c site p h))))).symm)

theorem finish_agreed {s serial out : CPU} {parent : BorrowScope} (c : WrapperEntry s)
    (loan : ParentBorrow (scope s) parent) (info : AffineResult s serial)
    (same : BorrowAgreement parent.protected serial out) : Result s out parent := by
  have reg (r : Reg) : out.reg r = serial.reg r := by simp only [CPU.reg, same.registers]
  refine ⟨?_, same.pc.symm.trans info.pc, (reg _).trans info.sp,
    fun i => (reg _).trans (info.saved i), fun r h => (reg _).trans (info.globals r h), ?_⟩
  · unfold xAddress yAddress
    rw [output_cells c loan same .xProduct, output_cells c loan same .yProduct]
    exact info.coordinates
  · intro p held offStack offOutput
    exact (same.memory p held).symm.trans (info.frame p offStack offOutput)

theorem scheduled {s : CPU} {parent : BorrowScope} (c : WrapperEntry s)
    (loan : ParentBorrow (scope s) parent) (env : MemorySchedule parent.protected) (tick : Nat) :
    ∃ states : Sequence (wrapperView s), states.Pointers ∧
      ∃ out, Scheduled (familyAt s.pc) env tick s (states.trace c.scoped) out ∧ Result s out parent ∧
      ∀ step ∈ states.trace c.scoped, ∀ a ∈ step, CallAccess parent (memoryEvent a) := by
  obtain ⟨states, pointers, serial, replay, info, scopeAccess⟩ := serial_actual c
  have access := fun step h a seen => ParentBorrow.access loan (scopeAccess step h a seen)
  have protectedCode (r : Image) (i : Nat) (hi : i < byteLength ((familyAt s.pc).bytes r)) :
      parent.protected ((familyAt s.pc).address r + BitVec.ofNat 64 i) := by
    apply loan.held
    apply Or.inl
    apply Or.inr
    apply wrapper_code_inside c r
    exact caller_region_contains_offset _ (wrapper_code_valid c r) i (by
      change i < byteLength ((familyAt s.pc).bytes r) + 2
      omega)
  obtain ⟨out, run, agrees⟩ := replay.scheduled env tick (BorrowAgreement.refl _ _)
    (fun e h a seen => within_scope (access e h a seen)) protectedCode
  exact ⟨states, pointers, out, run, finish_agreed c loan info agrees, access⟩

theorem equal {s t : CPU} {p q : BorrowScope} (cs : WrapperEntry s) (ct : WrapperEntry t)
    (shared : SamePublic s t) (ls : ParentBorrow (scope s) p) (lt : ParentBorrow (scope t) q)
    (es : MemorySchedule p.protected) (et : MemorySchedule q.protected) (ticks tickt : Nat) :
    ∃ events left right, Scheduled (familyAt s.pc) es ticks s events left ∧ Result s left p ∧
      Scheduled (familyAt t.pc) et tickt t events right ∧ Result t right q ∧
      (∀ step ∈ events, ∀ a ∈ step, CallAccess p (memoryEvent a)) ∧
      (∀ step ∈ events, ∀ a ∈ step, CallAccess q (memoryEvent a)) := by
  obtain ⟨xs, xptr, left, rx, ox, ax⟩ := scheduled cs ls es ticks
  obtain ⟨ys, yptr, right, ry, oy, ay⟩ := scheduled ct lt et tickt
  have traceEq := Sequence.public_trace cs.scoped ct.scoped xptr yptr (wrapper_public shared)
  rw [← traceEq] at ry ay
  exact ⟨xs.trace cs.scoped, left, right, rx, ox, ry, oy, ax, ay⟩

end Discv5.Imported.Secp256k1PointAffine.RISCV64
