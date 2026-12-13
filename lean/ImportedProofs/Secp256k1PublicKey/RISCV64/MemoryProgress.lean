import ImportedProofs.Secp256k1PublicKey.RISCV64.StackResources

set_option maxRecDepth 12000

set_option maxHeartbeats 6000000

namespace Discv5.Imported.Secp256k1PublicKey.RISCV64

open Crypto.RISCV64 (CPU Addr Access Memory)
open Crypto.RISCV64.Linked (Loaded Images Replay)
open Crypto.Baseline (Region)
open Crypto.P256.ModPow.RISCV64 (Readable Writable)
open Crypto.P256.ModAdd.RISCV64 (readLimbs)
open Crypto.ARM64.Imported (caller_region_contains_offset read8_of_cell allPerm_true_iff)
open Crypto.Keccak256 (byteLength)

structure MemoryProgress (s t : CPU) : Prop where
  frame : ∀ p, ¬(fullStack s).Contains p → t.mem.cells p = s.mem.cells p
  grants : ∀ a : Access, a.permitted s.mem = true → a.permitted t.mem = true
  perms : ∀ p, t.mem.perm p = s.mem.perm p

theorem MemoryProgress.readable {s t : CPU} {r : Region} (h : MemoryProgress s t)
    (read : Readable s.mem r) : Readable t.mem r := by
  refine ⟨read.extent, read.aligned, fun p hit => ?_⟩
  have prev : (Access.read p .byte).permitted s.mem = true := by
    simpa [Access.permitted, Crypto.RISCV64.Width.bytes, Nat.mod_one] using read.bytes p hit
  simpa [Access.permitted, Crypto.RISCV64.Width.bytes, Nat.mod_one] using h.grants _ prev

theorem MemoryProgress.writable {s t : CPU} {r : Region} (h : MemoryProgress s t)
    (write : Writable s.mem r) : Writable t.mem r := by
  refine ⟨write.extent, write.aligned, fun p hit => ?_⟩
  have prev : (Access.write p .byte).permitted s.mem = true := by
    simpa [Access.permitted, Crypto.RISCV64.Width.bytes, Nat.mod_one] using write.bytes p hit
  simpa [Access.permitted, Crypto.RISCV64.Width.bytes, Nat.mod_one] using h.grants _ prev

theorem MemoryProgress.exec {s t : CPU} (h : MemoryProgress s t) {p : Addr} {n : Nat}
    (exec : s.mem.canExec p n = true) : t.mem.canExec p n = true :=
  (Crypto.HMACSHA256.RISCV64.allPerm_eq_of_perm h.perms (·.x) p n).trans exec

theorem MemoryProgress.code {s t : CPU} (h : MemoryProgress s t)
    {I : Type} (f : Images I) (loaded : Loaded f s.mem)
    (val : ∀ r, (⟨f.address r, byteLength (f.bytes r)⟩ : Region).Valid)
    (away : ∀ r, (fullStack s).Disjoint ⟨f.address r, byteLength (f.bytes r)⟩) : Loaded f t.mem := by
  constructor
  · intro r i fit
    have kept := h.frame _ (fun hx => away r _ ⟨hx, caller_region_contains_offset _ (val r) i fit⟩)
    exact (congrArg UInt8.ofBitVec (read8_of_cell _ kept)).trans (loaded.bytes r i fit)
  · intro r i fit
    dsimp only
    rw [h.perms]
    exact loaded.readOnly r i fit

theorem MemoryProgress.limbs {s t : CPU} (h : MemoryProgress s t)
    {r : Region} (extent : r.Valid) (away : (fullStack s).Disjoint r)
    (off : Nat) (fit : off + 32 ≤ r.bytes) :
    readLimbs t.mem (r.base + BitVec.ofNat 64 off) = readLimbs s.mem (r.base + BitVec.ofNat 64 off) := by
  apply Secp256k1PointAffine.RISCV64.limbs_region (r := Crypto.HMACSHA256.regionSlice r off 32) rfl
    (Crypto.HMACSHA256.regionSlice_valid _ _ _ extent fit)
  intro p hit
  exact h.frame p (fun hs => away p ⟨hs,Crypto.HMACSHA256.regionSlice_inside _ _ _ extent fit p hit⟩)

theorem MemoryProgress.word {s t : CPU} (h : MemoryProgress s t)
    {r : Region} (extent : r.Valid) (away : (fullStack s).Disjoint r)
    (off : Nat) (fit : off + 8 ≤ r.bytes) :
    t.mem.read64 (r.base + BitVec.ofNat 64 off) = s.mem.read64 (r.base + BitVec.ofNat 64 off) := by
  apply Secp256k1PointAffine.RISCV64.read64_agree
  intro i hi
  rw [BitVec.add_assoc, ← BitVec.ofNat_add]
  exact h.frame _ (fun hs => away _ ⟨hs,caller_region_contains_offset _ extent _ (by omega)⟩)

theorem MemoryProgress.after_replay {I : Type} {img : Images I} {s a t : CPU} {events : List (List Access)}
    (h : MemoryProgress s a) (run : Replay img a events t)
    (frame : ∀ p, ¬(fullStack s).Contains p → t.mem.cells p = a.mem.cells p) : MemoryProgress s t :=
  ⟨fun p off => (frame p off).trans (h.frame p off),
    fun access yes => run.keeps_access access (h.grants access yes), fun p => (run.keeps_permissions p).trans (h.perms p)⟩

theorem wrapper_permissions (ops : List Op) (s : CPU) (p : Addr) :
    (executeWrapper ops s).mem.perm p = s.mem.perm p := by
  induction ops generalizing s with
  | nil => rfl
  | cons op tail ih => exact (ih (op.step s)).trans (op_permissions op s p)

end Discv5.Imported.Secp256k1PublicKey.RISCV64
