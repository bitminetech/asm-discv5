import ImportedProofs.Discv5MessageDecrypt.RISCV64.ParentLayout
import Proofs.HMACSHA256.RISCV64Borrowing

namespace Discv5.MessageDecrypt.RISCV64
open LeanRV64D
open Crypto.RISCV64 Crypto.RISCV64.SailPort
open Crypto.Baseline (BorrowScope)
open Crypto.HMACSHA256.RISCV64 (ScopedPermissions)
open Crypto.ARM64.Imported (allPerm_true_iff)
open Discv5.Reseed.RISCV64

set_option maxRecDepth 18000
set_option linter.unnecessarySimpa false

noncomputable def childPermission (scope : BorrowScope) (mem : Memory) (p : Addr) : Option Arm64.Perm := by
  classical
  exact if scope.protected p then
    (mem.perm p).map fun q => { q with w := q.w && decide (scope.exclusive p) }
  else none

noncomputable def childView (scope : BorrowScope) (s : CPU) : CPU :=
  { s with mem := Arm64.Memory.ofFn s.mem.read8 (childPermission scope s.mem) }

@[simp] theorem child_byte (scope : BorrowScope) (s : CPU) (p : Addr) :
    (childView scope s).mem.read8 p = s.mem.read8 p := rfl

theorem child_perm (scope : BorrowScope) (s : CPU) (p : Addr) :
    (childView scope s).mem.perm p = childPermission scope s.mem p := by
  classical
  unfold childView childPermission
  by_cases protect : scope.protected p
  · cases h : s.mem.cells p with
    | none => simp [protect, Arm64.Memory.ofFn, Arm64.Memory.perm, h]
    | some cell =>
      rcases cell with ⟨opt, byte⟩
      cases opt <;> simp [protect, Arm64.Memory.ofFn, Arm64.Memory.perm, h, Arm64.Perm.rwx]
  · simp [protect, Arm64.Memory.ofFn, Arm64.Memory.perm]

theorem child_scoped (scope : BorrowScope) (s : CPU) :
    ScopedPermissions scope (childView scope s).mem := by
  classical
  refine ⟨?_, ?_, ?_⟩
  · intro p read
    by_contra h
    simp [child_perm, childPermission, h] at read
  · intro p exec
    by_contra h
    simp [child_perm, childPermission, h] at exec
  · intro p write
    by_contra h
    by_cases on : scope.protected p
    · cases q : s.mem.perm p <;> simp [child_perm, childPermission, on, h, q] at write
    · simp [child_perm, childPermission, on] at write


noncomputable def restoreRights (initial current : CPU) : CPU :=
  { current with mem := Arm64.Memory.ofFn current.mem.read8 initial.mem.perm }

theorem restore_permission (initial current : CPU) :
    SamePermission initial (restoreRights initial current) := by
  intro p
  cases h : initial.mem.cells p with
  | none => simp [restoreRights, Arm64.Memory.ofFn, Arm64.Memory.perm, h]
  | some cell =>
    rcases cell with ⟨opt, byte⟩
    cases opt <;> simp [restoreRights, Arm64.Memory.ofFn, Arm64.Memory.perm, Arm64.Perm.rwx, h]

theorem restore_lazy (initial current : CPU) (p : Addr) :
    (restoreRights initial current).mem.isLazyFree p = false := by
  cases h : initial.mem.cells p with
  | none => simp [restoreRights, Arm64.Memory.ofFn, Arm64.Memory.perm, Arm64.Memory.isLazyFree, h]
  | some cell =>
    rcases cell with ⟨opt, byte⟩
    cases opt <;> simp [restoreRights, Arm64.Memory.ofFn, Arm64.Memory.perm, Arm64.Memory.isLazyFree, Arm64.Perm.rwx, h]

private theorem all_no_lazy_of_pointwise (m : Memory) (a : Addr) (n : Nat)
    (h : ∀ i < n, m.isLazyFree (a + BitVec.ofNat 64 i) = false) :
    m.allNoLazyFree a n = true := by
  induction n generalizing a with
  | zero => rfl
  | succ n ih =>
    simp only [Arm64.Memory.allNoLazyFree, Bool.and_eq_true, Bool.not_eq_true']
    refine ⟨by simpa using h 0 (by omega), ih _ ?_⟩
    intro i fit
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]
    exact h (1 + i) (by omega)

private theorem child_bit_refines {scope : BorrowScope} {initial current : CPU}
    (rights : SamePermission (childView scope initial) current)
    {p : Addr} {test : Option Arm64.Perm → Bool}
    (off : test none = false)
    (refines : ∀ (q : Arm64.Perm) (allow : Bool),
       test (some { q with w := q.w && allow }) = true → test (some q) = true)
    (permit : test (current.mem.perm p) = true) :
    scope.protected p ∧ test ((restoreRights initial current).mem.perm p) = true := by
  classical
  rw [← rights, child_perm] at permit
  rw [← restore_permission initial current p]
  by_cases on : scope.protected p
  · refine ⟨on, ?_⟩
    cases h : initial.mem.perm p with
    | none => simp [childPermission, on, h, off] at permit
    | some q => exact refines q (decide (scope.exclusive p)) (by simpa [childPermission, on, h] using permit)
  · simp [childPermission, on, off] at permit

private theorem child_exec_refines {scope : BorrowScope} {initial current : CPU}
    (rights : SamePermission (childView scope initial) current)
    (a : Addr) (n : Nat) (ok : current.mem.canExec a n = true) :
    (restoreRights initial current).mem.canExec a n = true := by
  apply (allPerm_true_iff _ _ _ _).mpr
  intro i fit
  exact (child_bit_refines rights (test := (·.x)) rfl (fun _ _ h => h) ((allPerm_true_iff _ _ _ _).mp ok i fit)).2

private theorem child_read_refines {scope : BorrowScope} {initial current : CPU}
    (rights : SamePermission (childView scope initial) current)
    (a : Addr) (n : Nat) (ok : current.mem.canRead a n = true) :
    (restoreRights initial current).mem.canRead a n = true := by
  rw [Arm64.Memory.canRead, Bool.and_eq_true] at ok ⊢
  have h (i : Nat) (fit : i < n) := child_bit_refines rights (test := (·.r)) rfl
    (fun _ _ h => h) ((allPerm_true_iff _ _ _ _).mp ok.1 i fit)
  exact ⟨(allPerm_true_iff _ _ _ _).mpr (fun i fit => (h i fit).2),
    all_no_lazy_of_pointwise _ _ _ (fun _ _ => restore_lazy _ _ _)⟩

private theorem child_write_refines {scope : BorrowScope} {initial current : CPU}
    (rights : SamePermission (childView scope initial) current)
    (a : Addr) (n : Nat) (ok : current.mem.canWrite a n = true) :
    (restoreRights initial current).mem.canWrite a n = true := by
  apply (allPerm_true_iff _ _ _ _).mpr
  intro i fit
  exact (child_bit_refines rights (test := fun q => q.w && !q.x) rfl
    (by
      intro q allow h
      change ((q.w && allow) && !q.x) = true at h
      change (q.w && !q.x) = true
      exact Bool.and_eq_true_iff.mpr ⟨(Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp h).1).1,
        (Bool.and_eq_true_iff.mp h).2⟩) ((allPerm_true_iff _ _ _ _).mp ok i fit)).2


theorem child_virtual_state {scope : BorrowScope} {layout : TranslatedMemory} {m : RegisterMachine} {s : CPU}
    (view : VirtualState layout m s) : VirtualState layout m (childView scope s) :=
  ⟨⟨view.regs.pc, view.regs.gprs⟩, view.ram⟩

/-- Logical subcall permissions narrow the writable view without changing the
Sail state, address translation, or mapped bytes. -/
theorem child_platform {scope : BorrowScope} {layout : TranslatedMemory} {ordinary : Addr → Prop}
    {entered : RegisterMachine} {initial : CPU} (platform : PeerPlatform layout ordinary entered initial) :
    PeerPlatform layout ordinary entered (childView scope initial) := by
  refine ⟨platform.native, platform.ownsOrdinary, ?_⟩
  intro m current system rights metadata view
  obtain ⟨fetch, data⟩ := platform.ram m (restoreRights initial current) system
    (restore_permission initial current) metadata ⟨⟨view.regs.pc, view.regs.gprs⟩, view.ram⟩
  refine ⟨?_, ?_⟩
  · intro a n width aligned executable
    have grant := fetch a n width aligned (child_exec_refines rights a n executable)
    exact ⟨grant.atBacking, grant.observedBytes, grant.consecutive⟩
  · intro bytes
    let grants := data bytes
    refine ⟨grants.profile, ?_, ?_⟩
    · intro reg delta width permit
      have allowed : (Access.read ((restoreRights initial current).reg reg + delta.signExtend 64) width).permitted
          (restoreRights initial current).mem = true := by
        simp only [Access.permitted, Bool.and_eq_true] at permit ⊢
        exact ⟨permit.1, child_read_refines rights _ _ permit.2⟩
      obtain ⟨translated, grant⟩ := grants.load reg delta width allowed
      exact ⟨translated, ⟨grant.atBacking, grant.observedBytes, grant.consecutive⟩⟩
    · intro reg delta width permit
      have allowed : (Access.write ((restoreRights initial current).reg reg + delta.signExtend 64) width).permitted
          (restoreRights initial current).mem = true := by
        simp only [Access.permitted, Bool.and_eq_true] at permit ⊢
        exact ⟨permit.1, child_write_refines rights _ _ permit.2⟩
      exact grants.store reg delta width allowed

#print axioms child_platform


open Crypto.AES128GCMAD.RISCV64 (Readable Writable)
open Crypto.HMACSHA256 (EncodedByteList)

private theorem child_r {scope : BorrowScope} {s : CPU} {p : Addr}
    (held : scope.protected p) :
    ((childView scope s).mem.perm p).r = (s.mem.perm p).r := by
  rw [child_perm]
  cases e : s.mem.perm p <;> simp [childPermission, held, e]

private theorem child_x {scope : BorrowScope} {s : CPU} {p : Addr}
    (held : scope.protected p) :
    ((childView scope s).mem.perm p).x = (s.mem.perm p).x := by
  rw [child_perm]
  cases e : s.mem.perm p <;> simp [childPermission, held, e]

private theorem child_lazy (scope : BorrowScope) (s : CPU) (p : Addr) :
    (childView scope s).mem.isLazyFree p = false := by
  by_cases held : scope.protected p
  · cases e : s.mem.cells p with
    | none => simp [childView, childPermission, held, e, Arm64.Memory.ofFn, Arm64.Memory.perm,
        Arm64.Memory.isLazyFree]
    | some a =>
      rcases a with ⟨q, v⟩
      cases q <;> simp [childView, childPermission, held, e, Arm64.Memory.ofFn, Arm64.Memory.perm,
        Arm64.Memory.isLazyFree, Arm64.Perm.rwx]
  · simp [childView, childPermission, held, Arm64.Memory.ofFn, Arm64.Memory.isLazyFree]

theorem child_readable {scope : BorrowScope} {s : CPU} {region : Crypto.Baseline.Region}
    (readable : Readable s.mem region) (held : ∀ p, region.Contains p → scope.protected p) :
    Readable (childView scope s).mem region := by
  refine ⟨readable.valid, ?_⟩
  intro p inside
  have canRead := readable.bytes p inside
  simp only [Arm64.Memory.canRead, Bool.and_eq_true] at canRead ⊢
  refine ⟨(allPerm_true_iff _ _ _ _).mpr ?_, all_no_lazy_of_pointwise _ _ _ (fun _ _ => child_lazy _ _ _)⟩
  intro i fit
  have zero : i = 0 := by omega
  subst i
  simp only [BitVec.add_zero]
  rw [child_r (held p inside)]
  simpa using (allPerm_true_iff _ _ _ _).mp canRead.1 0 (by decide)

theorem child_writable {scope : BorrowScope} {s : CPU} {region : Crypto.Baseline.Region}
    (writable : Writable s.mem region) (held : ∀ p, region.Contains p → scope.exclusive p) :
    Writable (childView scope s).mem region := by
  refine ⟨child_readable writable.toReadable (fun p h => .inr (held p h)), ?_⟩
  intro p inside
  have canWrite := writable.writes p inside
  simp only [Arm64.Memory.canWrite, Arm64.Memory.allPerm, Bool.and_true] at canWrite ⊢
  rw [child_perm]
  have on := held p inside
  have covered : scope.protected p := .inr on
  cases e : s.mem.perm p <;> simpa [childPermission, covered, e, on] using canWrite

theorem child_executable {scope : BorrowScope} {s : CPU} {address : Addr} {n : Nat}
    (grant : s.mem.canExec address n = true)
    (held : ∀ i < n, scope.protected (address + BitVec.ofNat 64 i)) :
    (childView scope s).mem.canExec address n = true := by
  apply (allPerm_true_iff _ (·.x) _ _).mpr
  intro i fit
  rw [child_x (held i fit)]
  exact (allPerm_true_iff _ _ _ _).mp grant i fit

theorem child_encoded {scope : BorrowScope} {s : CPU} {address : Addr} {value : Crypto.Reference.ByteList}
    (known : EncodedByteList s.mem address value) : EncodedByteList (childView scope s).mem address value :=
  ⟨known.size, known.offset, known.count, known.bytes⟩

theorem child_code_readonly {scope : BorrowScope} {s : CPU} (p : Addr)
    (held : scope.protected p) (readOnly : ((s.mem.perm p).w && !(s.mem.perm p).x) = false) :
    (((childView scope s).mem.perm p).w && !((childView scope s).mem.perm p).x) = false := by
  classical
  rw [child_perm]
  cases e : s.mem.perm p with
  | none => simp [childPermission, held, e]
  | some q =>
    simp only [childPermission, held, if_true, e, Option.map_some]
    change ((q.w && decide (scope.exclusive p)) && !q.x) = false
    rw [e] at readOnly
    change (q.w && !q.x) = false at readOnly
    by_cases w : q.w = true <;> by_cases x : q.x = true <;> simp_all

#print axioms child_writable
#print axioms child_executable
end Discv5.MessageDecrypt.RISCV64
