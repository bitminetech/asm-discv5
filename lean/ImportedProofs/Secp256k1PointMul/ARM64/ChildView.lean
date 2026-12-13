import ImportedProofs.Secp256k1PointMul.ARM64.Geometry

/-!
The permission view preserves stored bytes and intersects permissions with the
child's borrowing scope. The native replay then restores the caller's wider
permission view for the same observations and machine transitions.

The generic permission and transport lemmas here are adapted from
`Proofs/BlsFp6Mul/RISCVMemoryView.lean` and `Proofs/BlsFp12Mul/{ARMView,
ARMViewReplay,ARMBorrowView}.lean` at asm-crypto
`0e78dcddb1b557574bd8c871eae3ee90ba2c0b91`.
-/

namespace Discv5.Imported.Secp256k1PointMul.ARM64

open Crypto.ARM64.Imported Crypto.Baseline
open Crypto.ChaCha20.ARM64 (execute)
open Crypto.Poly1305.ARM64 (LinkedOperation localInstruction local_cases local_accesses extraScalar)
open Crypto.HMACSHA256.ARM64 (ScopedPermissions)
open Classical

abbrev Addr := BitVec 64

noncomputable def restrictPerm (scope : BorrowScope) (p : Addr)
    (perm : Option Arm64.Perm) : Option Arm64.Perm :=
  if scope.protected p then
    perm.map fun flags => { flags with w := flags.w && decide (scope.exclusive p) }
  else none

/-- Keep the values of all physical bytes and intersect the grants with the current call's scope. -/
noncomputable def restrictMem (scope : BorrowScope) (m : Arm64.Memory) : Arm64.Memory :=
  ⟨fun p => (m.cells p).map fun (perm, byte) => (restrictPerm scope p perm, byte)⟩


@[simp] theorem restricted_read8 (scope : BorrowScope) (m : Arm64.Memory) (p : Addr) :
    (restrictMem scope m).read8 p = m.read8 p := by
  unfold restrictMem Arm64.Memory.read8
  cases h : m.cells p <;> simp [h]

@[simp] theorem restricted_read32 (scope : BorrowScope) (m : Arm64.Memory) (p : Addr) :
    (restrictMem scope m).read32 p = m.read32 p := by
  simp only [Arm64.Memory.read32, restricted_read8]

@[simp] theorem restricted_read64 (scope : BorrowScope) (m : Arm64.Memory) (p : Addr) :
    (restrictMem scope m).read64 p = m.read64 p := by
  simp only [Arm64.Memory.read64, restricted_read8]

theorem restrict_write8 (scope : BorrowScope) (m : Arm64.Memory) (p : Addr) (v : BitVec 8) :
    restrictMem scope (m.write8 p v) = (restrictMem scope m).write8 p v := by
  ext q
  by_cases eq : q = p
  · subst q
    simp only [restrictMem, Arm64.Memory.write8, Arm64.Memory.rawPerm]
    unfold restrictPerm
    split <;> rename_i held
    all_goals
      cases h : m.cells p with
      | none => simp
      | some pair => rcases pair with ⟨perm, old⟩; cases perm <;> simp
  · simp [restrictMem, Arm64.Memory.write8, eq]

@[simp] theorem restrict_write32 (scope : BorrowScope) (m : Arm64.Memory) (p : Addr) (v : BitVec 32) :
    restrictMem scope (m.write32 p v) = (restrictMem scope m).write32 p v := by
  simp only [Arm64.Memory.write32, restrict_write8]

@[simp] theorem restrict_write64 (scope : BorrowScope) (m : Arm64.Memory) (p : Addr) (v : BitVec 64) :
    restrictMem scope (m.write64 p v) = (restrictMem scope m).write64 p v := by
  simp only [Arm64.Memory.write64, restrict_write8]

private theorem scoped_read (scope : BorrowScope) (m : Arm64.Memory) (p : Addr) :
    ((restrictMem scope m).perm p).r = ((m.perm p).r && decide (scope.protected p)) := by
  by_cases holds : scope.protected p
  all_goals cases h : m.cells p with
  | none => simp [restrictMem, restrictPerm, Arm64.Memory.perm, h, holds]
  | some c =>
    rcases c with ⟨perm, value⟩
    cases perm <;> simp [restrictMem, restrictPerm, Arm64.Memory.perm, h, holds, Arm64.Perm.rwx]

private theorem scoped_exec (scope : BorrowScope) (m : Arm64.Memory) (p : Addr) :
    ((restrictMem scope m).perm p).x = ((m.perm p).x && decide (scope.protected p)) := by
  by_cases holds : scope.protected p
  all_goals cases h : m.cells p with
  | none => simp [restrictMem, restrictPerm, Arm64.Memory.perm, h, holds]
  | some c =>
    rcases c with ⟨perm, value⟩
    cases perm <;> simp [restrictMem, restrictPerm, Arm64.Memory.perm, h, holds, Arm64.Perm.rwx]

private theorem scoped_write (scope : BorrowScope) (m : Arm64.Memory) (p : Addr) :
    (((restrictMem scope m).perm p).w && !((restrictMem scope m).perm p).x) =
      (((m.perm p).w && !(m.perm p).x) && decide (scope.exclusive p)) := by
  by_cases holds : scope.protected p
  · cases h : m.cells p with
    | none => simp [restrictMem, restrictPerm, Arm64.Memory.perm, h, holds]
    | some c =>
      rcases c with ⟨perm, value⟩
      cases perm <;>
        simp [restrictMem, restrictPerm, Arm64.Memory.perm, h, holds, Arm64.Perm.rwx,
          Bool.and_assoc, Bool.and_comm, Bool.and_left_comm]
  · have outside : ¬scope.exclusive p := fun hit => holds (.inr hit)
    cases h : m.cells p with
    | none => simp [restrictMem, restrictPerm, Arm64.Memory.perm, h, holds]
    | some c =>
      rcases c with ⟨perm, value⟩
      cases perm <;> simp [restrictMem, restrictPerm, Arm64.Memory.perm, h, holds, outside, Arm64.Perm.rwx]

theorem restricted_scope (scope : BorrowScope) (m : Arm64.Memory) : ScopedPermissions scope (restrictMem scope m) := by
  refine ⟨?_, ?_, ?_⟩ <;> intro p h
  · rw [scoped_read] at h
    simp only [Bool.and_eq_true] at h
    exact of_decide_eq_true h.2
  · rw [scoped_exec] at h
    simp only [Bool.and_eq_true] at h
    exact of_decide_eq_true h.2
  · rw [scoped_write] at h
    simp only [Bool.and_eq_true] at h
    exact of_decide_eq_true h.2

private theorem scoped_lazy (scope : BorrowScope) (m : Arm64.Memory) (p : Addr) :
    (restrictMem scope m).isLazyFree p = (m.isLazyFree p && decide (scope.protected p)) := by
  by_cases holds : scope.protected p
  all_goals cases h : m.cells p with
  | none => simp [restrictMem, restrictPerm, Arm64.Memory.isLazyFree, h, holds]
  | some c =>
    rcases c with ⟨perm, value⟩
    cases perm <;> simp [restrictMem, restrictPerm, Arm64.Memory.isLazyFree, h, holds]

private theorem restricted_lazy_range {scope : BorrowScope} {m : Arm64.Memory} {p : Addr} {n : Nat}
    (held : ∀ i < n, scope.protected (p + BitVec.ofNat 64 i)) :
    (restrictMem scope m).allNoLazyFree p n = m.allNoLazyFree p n := by
  induction n generalizing p with
  | zero => rfl
  | succ n ih =>
    have first : scope.protected p := by simpa using held 0 (by omega)
    have rest : ∀ i < n, scope.protected (p + 1#64 + BitVec.ofNat 64 i) := by
      intro i hi
      rw [BitVec.add_assoc, ← BitVec.ofNat_add]
      exact held (1 + i) (by omega)
    simp only [Arm64.Memory.allNoLazyFree, scoped_lazy, first, decide_true, Bool.and_true, ih rest]

theorem restricted_read {scope : BorrowScope} {m : Arm64.Memory} {p : Addr} {n : Nat}
    (held : ∀ i < n, scope.protected (p + BitVec.ofNat 64 i)) :
    (restrictMem scope m).canRead p n = m.canRead p n := by
  have eq : (restrictMem scope m).allPerm (·.r) p n = m.allPerm (·.r) p n := by
    apply Bool.eq_iff_iff.mpr
    simp only [allPerm_true_iff, scoped_read, Bool.and_eq_true]
    exact ⟨fun h i hi => (h i hi).1, fun h i hi => ⟨h i hi, decide_eq_true (held i hi)⟩⟩
  simp only [Arm64.Memory.canRead, eq, restricted_lazy_range held]

theorem restricted_write {scope : BorrowScope} {m : Arm64.Memory} {p : Addr} {n : Nat}
    (held : ∀ i < n, scope.exclusive (p + BitVec.ofNat 64 i)) :
    (restrictMem scope m).canWrite p n = m.canWrite p n := by
  apply Bool.eq_iff_iff.mpr
  simp only [Arm64.Memory.canWrite, allPerm_true_iff, scoped_write, Bool.and_eq_true]
  exact ⟨fun h i hi => (h i hi).1, fun h i hi => ⟨h i hi, decide_eq_true (held i hi)⟩⟩

theorem restricted_exec {scope : BorrowScope} {m : Arm64.Memory} {p : Addr} {n : Nat}
    (held : ∀ i < n, scope.protected (p + BitVec.ofNat 64 i)) :
    (restrictMem scope m).canExec p n = m.canExec p n := by
  apply Bool.eq_iff_iff.mpr
  simp only [Arm64.Memory.canExec, allPerm_true_iff, scoped_exec, Bool.and_eq_true]
  exact ⟨fun h i hi => (h i hi).1, fun h i hi => ⟨h i hi, decide_eq_true (held i hi)⟩⟩

noncomputable def view (scope : BorrowScope) (s : Arm64.State) : Arm64.State :=
  s.setMem (restrictMem scope s.mem)

theorem view_scoped (sc : BorrowScope) (mem : Arm64.Memory) : ScopedPermissions sc (restrictMem sc mem) :=
  restricted_scope sc mem

@[simp] theorem view_mem (sc : BorrowScope) (s : Arm64.State) : (view sc s).mem = restrictMem sc s.mem := rfl
@[simp] theorem view_pc (sc : BorrowScope) (s : Arm64.State) : (view sc s).pc = s.pc := rfl
@[simp] theorem view_live (sc : BorrowScope) (s : Arm64.State) : (view sc s).status = s.status := rfl
@[simp] theorem view_sp (sc : BorrowScope) (s : Arm64.State) : (view sc s).sp = s.sp := rfl

@[simp] theorem view_reg (sc : BorrowScope) (s : Arm64.State) (r : Arm64.Reg) :
    (view sc s).readReg64 r = s.readReg64 r := locality_read_setMem _ _ _

private theorem readSized_view (sc : BorrowScope) (m : Arm64.Memory) (w : Arm64.MemWidth) (sign : Bool) (p : Word) :
    (restrictMem sc m).readSized w sign p = m.readSized w sign p := by
  cases w <;> simp [Arm64.Memory.readSized, Arm64.Memory.read16]

private theorem writeSized_view (sc : BorrowScope) (m : Arm64.Memory) (w : Arm64.MemWidth) (p value : Word) :
    restrictMem sc (m.writeSized w p value) = (restrictMem sc m).writeSized w p value := by
  cases w <;> simp [Arm64.Memory.writeSized, Arm64.Memory.write16, restrict_write8]

theorem data_view (sc : BorrowScope) (op : Arm64.Instr) (s : Arm64.State) :
    dataAccesses op (view sc s) = dataAccesses op s := by
  cases op <;> simp only [dataAccesses, view, locality_address_setMem]

private theorem read_guard {sc : BorrowScope} {m : Arm64.Memory} {p : Word} {n : Nat}
    (ready : (restrictMem sc m).canRead p n = true) :
    (restrictMem sc m).canRead p n = m.canRead p n := by
  simp only [Arm64.Memory.canRead, Bool.and_eq_true] at ready
  have perm := (allPerm_true_iff _ _ _ _).mp ready.1
  exact restricted_read (fun i hi => (view_scoped sc m).read _ (perm i hi))

private theorem write_guard {sc : BorrowScope} {m : Arm64.Memory} {p : Word} {n : Nat}
    (ready : (restrictMem sc m).canWrite p n = true) :
    (restrictMem sc m).canWrite p n = m.canWrite p n := by
  have perm := (allPerm_true_iff _ _ _ _).mp ready
  exact restricted_write (fun i hi => (view_scoped sc m).write _ (perm i hi))

set_option maxRecDepth 18000 in
set_option maxHeartbeats 6000000 in
private theorem local_view (sc : BorrowScope) (op : Arm64.Instr) (s : Arm64.State)
    (admitted : localInstruction op = true)
    (live : (execute op (view sc s)).status = .Running) :
    execute op (view sc s) = view sc (execute op s) := by
  have permitted := local_accesses op (view sc s) admitted live
  rw [data_view, view_mem] at permitted
  have freeCommute (i : Arm64.Instr) (free : memoryFreeInstruction i = true) :
      execute i (view sc s) = view sc (execute i s) := by
    change Arm64.execInstWithSvc Arm64.noSyscalls i (s.setMem (restrictMem sc s.mem)) =
      view sc (Arm64.execInstWithSvc Arm64.noSyscalls i s)
    rw [memory_free_setMem i free]
    have mem := congrArg Arm64.State.mem (memory_free_setMem i free s s.mem)
    rw [locality_setMem_self, locality_mem_setMem] at mem
    rw [view, mem]
  cases op
  case ldr w size signed dst addr =>
    have grant : (restrictMem sc s.mem).canRead (Arm64.evalAddrMode s addr).1 size.bytes = true :=
      permitted ⟨false, (Arm64.evalAddrMode s addr).1, size.bytes⟩ (by simp [dataAccesses])
    have eq := read_guard grant
    simp only [execute, Arm64.execInstWithSvc, Arm64.execLdr, view, locality_alignment_setMem,
      locality_address_setMem, locality_mem_setMem, eq, readSized_view]
    repeat' split
    all_goals simp only [locality_status_setMem, locality_writeReg64_setMem, locality_writeReg_setMem,
      locality_advance_setMem, locality_mem_status, locality_mem_writeReg64, locality_mem_writeReg, mem_advance]
  case str size src addr =>
    have grant : (restrictMem sc s.mem).canWrite (Arm64.evalAddrMode s addr).1 size.bytes = true :=
      permitted ⟨true, (Arm64.evalAddrMode s addr).1, size.bytes⟩ (by simp [dataAccesses])
    have eq := write_guard grant
    simp only [execute, Arm64.execInstWithSvc, Arm64.execStr, view, locality_alignment_setMem,
      locality_address_setMem, locality_mem_setMem, locality_read_setMem, eq]
    repeat' split
    all_goals simp only [locality_status_setMem, locality_writeReg64_setMem, locality_advance_setMem,
      locality_mem_status, locality_mem_setMem,
      locality_setMem_twice, writeSized_view]
  case ldp w signed dstA dstB addr =>
    have one : (restrictMem sc s.mem).canRead (Arm64.evalAddrMode s addr).1 (pairSize w signed).bytes = true :=
      permitted _ (locality_ldp_first_member w signed dstA dstB addr s)
    have two : (restrictMem sc s.mem).canRead ((Arm64.evalAddrMode s addr).1 + pairStep w signed)
        (pairSize w signed).bytes = true := permitted _ (locality_ldp_second_member w signed dstA dstB addr s)
    have first := read_guard one
    have second := read_guard two
    cases w <;> cases signed <;>
      simp only [execute, Arm64.execInstWithSvc, Arm64.execLdp, view, locality_alignment_setMem,
        locality_address_setMem, locality_mem_setMem, pairSize, pairStep, Bool.false_eq_true, if_false] at first second ⊢
    all_goals rw [first, second]
    all_goals simp only [readSized_view]
    all_goals repeat' split
    all_goals simp only [locality_status_setMem, locality_writeReg64_setMem, locality_writeReg_setMem,
      locality_advance_setMem, locality_mem_status, locality_mem_writeReg64, locality_mem_writeReg, mem_advance]
  case stp w srcA srcB addr =>
    have one : (restrictMem sc s.mem).canWrite (Arm64.evalAddrMode s addr).1 (pairSize w false).bytes = true :=
      permitted _ (locality_stp_first_member w srcA srcB addr s)
    have two : (restrictMem sc s.mem).canWrite ((Arm64.evalAddrMode s addr).1 + pairStep w false)
        (pairSize w false).bytes = true := permitted _ (locality_stp_second_member w srcA srcB addr s)
    have first := write_guard one
    have second := write_guard two
    cases w <;> simp only [execute, Arm64.execInstWithSvc, Arm64.execStp, view, locality_alignment_setMem,
      locality_address_setMem, locality_mem_setMem, locality_read_setMem, pairSize, pairStep, Bool.false_eq_true, if_false] at first second ⊢
    all_goals rw [first, second]
    all_goals repeat' split
    all_goals simp only [locality_status_setMem, locality_writeReg64_setMem, locality_advance_setMem,
      locality_mem_status, locality_mem_setMem, locality_setMem_twice,
      writeSized_view]
  case addSubCarry w op dst a b =>
    cases s; cases w <;> cases op <;> cases dst <;> rfl
  case condSelect w ty cond dst a b =>
    cases s; cases w <;> cases ty <;> cases dst <;> rfl
  case dataProc3 w op dst a b c =>
    cases s; cases w <;> cases op <;> cases dst <;> rfl
  all_goals first | exact freeCommute _ rfl | simp [localInstruction, permittedInstruction, extraScalar] at admitted

theorem operation_view (sc : BorrowScope) (op : Arm64.Instr) (s : Arm64.State)
    (allowed : LinkedOperation op) (live : (execute op (view sc s)).status = .Running) :
    execute op (view sc s) = view sc (execute op s) := by
  cases allowed with
  | localStep ordinary => exact local_view sc op s ordinary live
  | call d => cases s; rfl

theorem data_observation_view (sc : BorrowScope) (op : Arm64.Instr) (s : Arm64.State)
    (same : execute op (view sc s) = view sc (execute op s)) :
    instructionObservation op (view sc s) = instructionObservation op s := by
  have after : Arm64.execInstWithSvc Arm64.noSyscalls op (view sc s) =
      view sc (Arm64.execInstWithSvc Arm64.noSyscalls op s) := same
  simp only [instructionObservation, after, view_pc, view_sp, data_view]


private theorem actual_fetch {sc : BorrowScope} {program : Arm64.Program} {s : Arm64.State} {op : Arm64.Instr}
    (small : program.fetchMem (view sc s).mem (view sc s).pc = some op) :
    program.fetchMem s.mem s.pc = some op := by
  rw [view_mem, view_pc] at small
  have exec := fetchMem_some_canExec program (restrictMem sc s.mem) s.pc op small
  have inspect := (allPerm_true_iff _ _ _ _).mp exec
  have equal := restricted_exec (m := s.mem) (fun i hi => (view_scoped sc s.mem).execute _ (inspect i hi))
  simpa only [Arm64.Program.fetchMem, equal, restricted_read32] using small

private theorem store_outside (m : Arm64.Memory) (p a : Word) (w : Arm64.MemWidth) (v : Word)
    (away : ∀ i < w.bytes, a + BitVec.ofNat 64 i ≠ p) :
    (m.writeSized w a v).cells p = m.cells p := by
  have delta : w.bytes ≤ (p - a).toNat := by
    by_contra! small
    exact away (p - a).toNat small (address_reconstruct a p)
  cases w
  case B8 =>
    exact cells_write8_outside _ _ _ _ (fun h => away 0 (by decide) (by simpa using h.symm))
  case H16 =>
    simp only [Arm64.Memory.writeSized, Arm64.Memory.write16]
    rw [cells_write8_outside, cells_write8_outside]
    · intro h; exact away 0 (by decide) (by simpa using h.symm)
    · intro h; exact away 1 (by decide) h.symm
  case W32 => exact write32_cells_outside _ _ _ _ delta
  case X64 => exact write64_cells_outside _ _ _ _ delta

private def WritesInside (sc : BorrowScope) (op : Arm64.Instr) (s : Arm64.State) : Prop :=
  ∀ a ∈ dataAccesses op s, a.write = true →
    ∀ i < a.bytes, sc.exclusive (a.address + BitVec.ofNat 64 i)

set_option maxRecDepth 18000 in
set_option maxHeartbeats 5500000 in
private theorem operation_frame (sc : BorrowScope) (op : Arm64.Instr) (s : Arm64.State)
    (allowed : LinkedOperation op) (bounded : WritesInside sc op s) (p : Word) (outside : ¬sc.exclusive p) :
    (execute op s).mem.cells p = s.mem.cells p := by
  cases allowed with
  | call => rfl
  | localStep localOp =>
    have pure (i : Arm64.Instr) (free : memoryFreeInstruction i = true) :
        (execute i s).mem.cells p = s.mem.cells p := by
      have same := congrArg Arm64.State.mem (memory_free_setMem i free s s.mem)
      simpa only [locality_setMem_self, locality_mem_setMem] using congrArg (fun m : Arm64.Memory => m.cells p) same
    have avoid {a : Word} {n : Nat} {i : Arm64.Instr}
        (inside : WritesInside sc i s) (used : (⟨true, a, n⟩ : DataAccess) ∈ dataAccesses i s) :
        ∀ j < n, a + BitVec.ofNat 64 j ≠ p := by
      intro j hj eq
      apply outside
      rw [← eq]
      exact inside _ used rfl j hj
    cases op
    case str size src addr =>
      have blocked := avoid bounded (show (⟨true, (Arm64.evalAddrMode s addr).1, size.bytes⟩ : DataAccess) ∈ _
        from by simp [dataAccesses])
      simp only [execute, Arm64.execInstWithSvc, Arm64.execStr]
      repeat' split
      all_goals simp only [locality_mem_status, locality_mem_writeReg64, locality_mem_setMem, mem_advance]
      all_goals first | rfl | exact store_outside _ _ _ _ _ blocked
    case stp w srcA srcB addr =>
      have first := avoid bounded (locality_stp_first_member w srcA srcB addr s)
      have second := avoid bounded (locality_stp_second_member w srcA srcB addr s)
      cases w <;> simp only [execute, Arm64.execInstWithSvc, Arm64.execStp,
        pairSize, pairStep, Bool.false_eq_true, if_false] at first second ⊢
      all_goals repeat' split
      all_goals simp only [locality_mem_status, locality_mem_writeReg64, locality_mem_setMem, mem_advance]
      all_goals first | rfl | exact (store_outside _ _ _ _ _ second).trans (store_outside _ _ _ _ _ first)
    case ldr =>
      simp only [execute, Arm64.execInstWithSvc, Arm64.execLdr]
      repeat' split
      all_goals simp only [locality_mem_status, locality_mem_writeReg64, locality_mem_writeReg, mem_advance]
    case ldp =>
      simp only [execute, Arm64.execInstWithSvc, Arm64.execLdp]
      repeat' split
      all_goals simp only [locality_mem_status, locality_mem_writeReg64, locality_mem_writeReg, mem_advance]
    case addSubCarry =>
      simp only [execute, Arm64.execInstWithSvc, Arm64.execAddSubCarry]
      repeat' split
      all_goals simp [Arm64.State.writeReg]
    case dataProc3 =>
      simp only [execute, Arm64.execInstWithSvc, Arm64.execDataProc3]
      repeat' split
      all_goals simp [Arm64.State.writeReg]
    case condSelect =>
      simp only [execute, Arm64.execInstWithSvc, Arm64.execCondSelect]
      repeat' split
      all_goals simp [Arm64.State.writeReg]
    all_goals first | exact pure _ rfl | simp [localInstruction, permittedInstruction, extraScalar] at localOp

private theorem pure_view {op : Arm64.Instr} (effect : Crypto.ARM64.Linked.PureOperation op)
    (sc : BorrowScope) (s : Arm64.State) : execute op (view sc s) = view sc (execute op s) := by
  have project (t : Arm64.State) : CPUProjection (view sc t) = CPUProjection t := by cases t; rfl
  have global (t : Arm64.State) : GlobalTail (view sc t) = GlobalTail t := by cases t; rfl
  have complete (t : Arm64.State) : CPUOverlay ((CPUProjection t).setMem t.mem) (GlobalTail t) = t := by
    cases t
    rfl
  have projection : CPUProjection (execute op (view sc s)) = CPUProjection (view sc (execute op s)) := by
    rw [effect.projects, project, project, effect.projects]
  have memory : (execute op (view sc s)).mem = (view sc (execute op s)).mem := by
    rw [effect.keepsMemory, view_mem, view_mem, effect.keepsMemory]
  have globals : GlobalTail (execute op (view sc s)) = GlobalTail (view sc (execute op s)) := by
    rw [effect.keepsPlatform, global, global, effect.keepsPlatform]
  calc
    _ = CPUOverlay ((CPUProjection (execute op (view sc s))).setMem (execute op (view sc s)).mem)
      (GlobalTail (execute op (view sc s))) := (complete _).symm
    _ = CPUOverlay ((CPUProjection (view sc (execute op s))).setMem (view sc (execute op s)).mem)
      (GlobalTail (view sc (execute op s))) := by rw [projection, memory, globals]
    _ = _ := complete _

private theorem linked_view {op : Arm64.Instr} (admitted : Crypto.ARM64.Linked.Operation op)
    (sc : BorrowScope) (s : Arm64.State) (running : (execute op (view sc s)).status = .Running) :
    execute op (view sc s) = view sc (execute op s) := by
  cases admitted with
  | localStep check => exact operation_view sc _ s (.localStep check) running
  | call word => exact operation_view sc _ s (.call word) running
  | pure effect => exact pure_view effect sc s

private theorem linked_write_frame {op : Arm64.Instr} (admitted : Crypto.ARM64.Linked.Operation op)
    (sc : BorrowScope) (s : Arm64.State) (running : (execute op (view sc s)).status = .Running)
    (p : Word) (outside : ¬sc.exclusive p) : (execute op s).mem.cells p = s.mem.cells p := by
  cases admitted with
  | call => rfl
  | pure effect => rw [effect.keepsMemory]
  | localStep check =>
    apply operation_frame sc _ s (.localStep check) _ p outside
    intro a hit write i fits
    have inView : a ∈ dataAccesses op (view sc s) := by rwa [data_view]
    have perm := local_accesses op (view sc s) check running a inView
    simp only [DataAccess.Allowed, write, if_true, view_mem] at perm
    exact (view_scoped sc s.mem).write _ ((allPerm_true_iff _ _ _ _).mp perm i fits)

/-- Lift a linked execution on a permission view to the complete caller memory.
    The view restricts authority while preserving every physical byte value. -/
theorem restore_linked_path {Image : Type} {imageAt : Image → Arm64.Program}
    {scope : BorrowScope} {small out : Arm64.State} {events : List InstructionObservation}
    (path : Crypto.ARM64.Linked.LinkedExecution imageAt small events out)
    (actual : Arm64.State) (seen : small = view scope actual) :
    ∃ final, Crypto.ARM64.Linked.LinkedExecution imageAt actual events final ∧
      out = view scope final ∧ ∀ p, ¬scope.exclusive p → final.mem.cells p = actual.mem.cells p := by
  induction path generalizing actual with
  | nil s live =>
    subst s
    exact ⟨actual, .nil _ live, rfl, fun _ _ => rfl⟩
  | @step s out op image obs allowed running site fetched rest ih =>
    subst s
    have runs := rest.first_running
    have eq := linked_view allowed scope actual runs
    have event := data_observation_view scope op actual eq
    obtain ⟨endState, checked, endpoint, untouched⟩ := ih _ eq
    rw [event]
    exact ⟨endState, .step (routine := image) allowed running site (actual_fetch fetched) checked, endpoint,
      fun p away => (untouched p away).trans (linked_write_frame allowed scope actual runs p away)⟩


theorem restrict_byte_read {sc : BorrowScope} {m : Arm64.Memory} {p : Word}
    (held : sc.protected p) (granted : m.canRead p 1 = true) : (restrictMem sc m).canRead p 1 = true := by
  have inRange : ∀ i < 1, sc.protected (p + BitVec.ofNat 64 i) := by
    intro i hi
    have atZero : i = 0 := by omega
    subst i
    simpa using held
  exact (restricted_read inRange).trans granted

theorem restrict_byte_write {sc : BorrowScope} {m : Arm64.Memory} {p : Word}
    (held : sc.exclusive p) (granted : m.canWrite p 1 = true) : (restrictMem sc m).canWrite p 1 = true := by
  have inRange : ∀ i < 1, sc.exclusive (p + BitVec.ofNat 64 i) := by
    intro i hi
    have atZero : i = 0 := by omega
    subst i
    simpa using held
  exact (restricted_write inRange).trans granted

set_option maxRecDepth 18000 in
theorem code_view {sc : BorrowScope} {program : Arm64.Program} {m : Arm64.Memory}
    (actual : program.CodeLoaded m)
    (held : ∀ i < program.code.length, sc.protected (program.base + BitVec.ofNat 64 i)) :
    program.CodeLoaded (restrictMem sc m) := by
  obtain ⟨aligned, endFits, contents⟩ := codeLoaded_iff.mp actual
  apply codeLoaded_iff.mpr
  refine ⟨aligned, endFits, ?_⟩
  intro i hi
  let p := program.base + BitVec.ofNat 64 i
  obtain ⟨value, flags, reclaimed⟩ := contents i hi
  change m.perm p = _ at flags
  change m.isLazyFree p = _ at reclaimed
  refine ⟨(restricted_read8 sc m p).trans value, ?_⟩
  change (restrictMem sc m).perm p = some Arm64.Perm.rx ∧ (restrictMem sc m).isLazyFree p = false
  have owned : sc.protected p := held i hi
  cases record : m.cells p with
  | none => simp [Arm64.Memory.perm, record] at flags
  | some entry =>
    obtain ⟨perm, byte⟩ := entry
    cases perm with
    | none => simp [Arm64.Memory.perm, record] at flags
    | some bit =>
      have rwx : bit.rwx = Arm64.Perm.rx := by
        simpa only [Arm64.Memory.perm, record, Option.some.injEq] using flags
      have lazy : bit.lazyFree = false := by simpa [Arm64.Memory.isLazyFree, record] using reclaimed
      cases bit
      simp [Arm64.Perm.rwx, Arm64.Perm.rx] at rwx
      simp [restrictMem, restrictPerm, Arm64.Memory.perm, Arm64.Memory.isLazyFree, record, owned, Arm64.Perm.rwx,
        Arm64.Perm.rx, rwx]
      exact lazy

end Discv5.Imported.Secp256k1PointMul.ARM64
