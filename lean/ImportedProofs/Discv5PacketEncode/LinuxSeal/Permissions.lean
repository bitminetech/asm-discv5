import ImportedProofs.Discv5PacketEncode.Access
import ImportedProofs.Discv5PacketEncode.LinuxSeal.UserSchedule

namespace Discv5.PacketSeal.RISCV64

open LeanRV64D
open Crypto.RISCV64 Crypto.RISCV64.SailPort
open Crypto.Baseline (BorrowScope)
open Crypto.ARM64.Imported (allPerm_true_iff)
open Discv5.Reseed.RISCV64
open Discv5.PacketEncode

set_option maxRecDepth 18000

noncomputable def childView (scope : BorrowScope) (s : CPU) : CPU :=
  s.write (viewMemory scope s.mem)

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
    (refines : ∀ (q : Option Arm64.Perm) (allow : Bool),
       test (some ⟨q.r,q.w && allow,q.x,false,true⟩) = true → test q = true)
    (permit : test (current.mem.perm p) = true) :
    scope.protected p ∧ test ((restoreRights initial current).mem.perm p) = true := by
  classical
  rw [← rights] at permit
  change test ((viewMemory scope initial.mem).perm p) = true at permit
  rw [viewMemory_perm] at permit
  rw [← restore_permission initial current p]
  by_cases on : scope.protected p
  · refine ⟨on, ?_⟩
    exact refines _ (decide (scope.exclusive p)) (by simpa only [viewPermission, if_pos on] using permit)
  · simp [viewPermission, on, off] at permit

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


theorem restored_view {layout : TranslatedMemory} {m : RegisterMachine} {initial current : CPU}
    (view : VirtualState layout m current) :
    VirtualState layout m (restoreRights initial current) :=
  ⟨⟨view.regs.pc, view.regs.gprs⟩, view.ram⟩

end Discv5.PacketSeal.RISCV64
