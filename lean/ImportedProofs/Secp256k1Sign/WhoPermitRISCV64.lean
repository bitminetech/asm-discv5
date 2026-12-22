import ImportedProofs.Secp256k1Sign.WhoInitialRISCV64

namespace Discv5.OnWhoareyou.RISCV64

open LeanRV64D Crypto.RISCV64 Crypto.RISCV64.SailPort
open Discv5.Reseed.RISCV64 (TranslatedMemory VirtualState SamePermission)
open Discv5.Bucket.RISCV64 (Placement)
open Discv5.RecordChange.RISCV64 (projection)
open Discv5.RecordBuild.RISCV64 (wrapperObservations)

set_option maxRecDepth 54000
set_option maxHeartbeats 4400000

variable {layout : TranslatedMemory} {ordinary : Addr → Prop} {r : Runtime layout ordinary}
    {p : Placement} {m n z : RegisterMachine} {s t : CPU} {i k : Input}
    {xs : List RequestFind.RISCV64.Access}

def spanBytes (live : Addr → Prop) (a : Addr) (n : Nat) :=
  ∀ j < n, live (a + BitVec.ofNat 64 j)

theorem Running.read (h : Running r m s) (a : Addr)
    (span : spanBytes r.reads a 8)
    (allowed : (Access.read a .double).permitted r.initial.mem = true) :
    (Access.read a .double).permitted s.mem = true := by
  have stable := fun p => h.permission p
  have eager := h.eager
  have preserved (p : Addr) (n : Nat) (bound : spanBytes r.reads p n)
      (ok : r.initial.mem.allNoLazyFree p n = true) :
      s.mem.allNoLazyFree p n = true := by
    induction n generalizing p with
    | zero => rfl
    | succ n ih =>
      simp [Arm64.Memory.allNoLazyFree] at ok ⊢
      refine ⟨eager _ (by simpa using bound 0 (by omega)) ok.1,ih _ ?_ ok.2⟩
      intro j hj
      rw [BitVec.add_assoc,show 1#64 = BitVec.ofNat 64 1 from rfl,← BitVec.ofNat_add]
      exact bound _ (by omega)
  simp only [Access.permitted,Arm64.Memory.canRead,Bool.and_eq_true] at allowed ⊢
  refine ⟨allowed.1,?_,preserved _ _ span allowed.2.2⟩
  simpa only [Width.bytes,Arm64.Memory.allPerm,← stable] using allowed.2.1

theorem Running.write (h : Running r m s) (a : Addr)
    (allowed : (Access.write a .double).permitted r.initial.mem = true) :
    (Access.write a .double).permitted s.mem = true := by
  have stable := fun p => h.permission p
  simpa only [Access.permitted,Arm64.Memory.canWrite,Width.bytes,Arm64.Memory.allPerm,← stable]
    using allowed

theorem Running.byte (h : Running r m s) (q : Addr)
    (watch : r.reads q) (allowed : (Access.read q .byte).permitted r.initial.mem = true) :
    (Access.read q .byte).permitted s.mem = true := by
  simp [Access.permitted,Width.bytes,Arm64.Memory.canRead,Arm64.Memory.allPerm,
    Arm64.Memory.allNoLazyFree,← show ∀ q, r.initial.mem.perm q = s.mem.perm q from h.permission] at allowed ⊢
  exact ⟨allowed.1,allowed.2.1,h.eager q watch allowed.2.2⟩

theorem Running.storeByte (h : Running r m s) (a : Addr)
    (allowed : (Access.write a .byte).permitted r.initial.mem = true) :
    (Access.write a .byte).permitted s.mem = true := by
  simpa only [Access.permitted,Arm64.Memory.canWrite,Width.bytes,Arm64.Memory.allPerm,← show ∀ q, r.initial.mem.perm q = s.mem.perm q from h.permission]
    using allowed

def ReadAccess (r : Runtime layout ordinary) (a : Addr) :=
  spanBytes r.reads a 8 ∧ (Access.read a .double).permitted r.initial.mem = true

end Discv5.OnWhoareyou.RISCV64
