import Proofs.Discv5DeriveKeysRISCV64Resources

namespace Discv5.DeriveKeys.RISCV64

open Crypto.Baseline (Region)
open Crypto.ARM64.Imported (caller_region_contains_offset read8_of_cell)
open Crypto.HMACSHA256 (Routine)
open Crypto.HMACSHA256.RISCV64
open Crypto.HKDFSHA256.RISCV64 (extract extractCallee extractFrame ExtractCall extractStack)
open Crypto.RISCV64 (CPU Memory callerImage)

set_option maxHeartbeats 2000000
set_option maxRecDepth 16000

variable {s u v : CPU} {layout : LinkLayout} {base : Address} {secret : ByteArray}

structure TextGrant (base : Address) (s : CPU) (routine : Routine) : Prop where
  valid : Region.Valid ⟨routineAddress base routine, routine.image.size⟩
  away : (stack s).Disjoint ⟨routineAddress base routine, routine.image.size⟩
  code : RoutineGrant base routine s.mem

theorem TextGrant.transfer {routine : Routine} (c : TextGrant base s routine)
    (kept : ∀ q, ¬ (stack s).Contains q → v.mem.cells q = s.mem.cells q)
    (access : AccessFrame s.mem v.mem) : RoutineGrant base routine v.mem := by
  refine ⟨?_, c.code.aligned, ?_⟩
  · intro j hj
    have hit := caller_region_contains_offset _ c.valid j hj
    have eq := kept (routineAddress base routine + BitVec.ofNat 64 j) fun h => c.away _ ⟨h, hit⟩
    exact (read8_of_cell _ eq).trans (c.code.loaded j hj)
  · unfold Arm64.Memory.canExec
    rw [allPerm_eq_of_perm access.perm]
    exact c.code.executable

theorem sameLazy {m n : Memory} (p : Address) (count : Nat)
    (kept : ∀ j, j < count → n.cells (p + BitVec.ofNat 64 j) = m.cells (p + BitVec.ofNat 64 j)) :
    n.allNoLazyFree p count = m.allNoLazyFree p count := by
  induction count generalizing p with
  | zero => rfl
  | succ k ih =>
    have same := kept 0 (by omega)
    simp only [BitVec.add_zero] at same
    rw [Arm64.Memory.allNoLazyFree, Arm64.Memory.allNoLazyFree, ih]
    · unfold Arm64.Memory.isLazyFree; rw [same]
    · intro j bound
      rw [BitVec.add_assoc, BitVec.add_comm 1#64, ← BitVec.ofNat_add]
      exact kept _ (by omega)

structure HashImage (base : Address) (s : CPU) : Prop extends HashLayout base s where
  entry : TextGrant base s entry
  key : TextGrant base s key
  finish : TextGrant base s finish
  sha : ShaCode (shaAddress base) s.mem
  extract : TextGrant base s extract

theorem HashImage.shaAt (i : HashImage base s)
    (kept : ∀ q, ¬ (stack s).Contains q → v.mem.cells q = s.mem.cells q)
    (access : AccessFrame s.mem v.mem) : ShaCode (shaAddress base) v.mem := by
  have cells (j : Nat) (hj : j < Crypto.RISCV64.image.size) :
      v.mem.cells (shaAddress base + BitVec.ofNat 64 j) =
      s.mem.cells (shaAddress base + BitVec.ofNat 64 j) :=
    kept _ fun h => i.stackSha _ ⟨h, caller_region_contains_offset _ i.shaValid j hj⟩
  refine ⟨fun j hj => (read8_of_cell _ (cells j hj)).trans (i.sha.loaded j hj),
    i.sha.aligned, i.shaValid, ?_, ?_, ?_⟩
  · unfold Arm64.Memory.canRead
    rw [allPerm_eq_of_perm access.perm, sameLazy _ _ cells]; exact i.sha.readable
  · unfold Arm64.Memory.canExec
    rw [allPerm_eq_of_perm access.perm]; exact i.sha.executable
  · intro j hj
    dsimp only
    rw [access.perm]
    exact i.sha.readonly j hj

end Discv5.DeriveKeys.RISCV64
