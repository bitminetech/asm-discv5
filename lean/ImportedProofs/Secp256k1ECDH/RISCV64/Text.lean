import ImportedProofs.Secp256k1ECDH.RISCV64.ScalarAccess

namespace Discv5.Imported.Secp256k1ECDH.RISCV64

open Crypto.RISCV64 (CPU Addr)
open Crypto.RISCV64.Linked (Images Loaded Replay)
open Crypto.Keccak256 (byteLength)
open Crypto.Poly1305.RISCV64 (CodeGrants)
open Crypto.ARM64.Imported (allPerm_true_iff)
open Crypto.HMACSHA256.RISCV64 (allPerm_eq_of_perm)

def part (base : Addr) (bytes : List (Array UInt8)) : Images Unit where
  bytes _ := bytes
  address _ := base
  decoder _ := Secp256k1PointMul.RISCV64.decodeChunk

structure Text (base : Addr) (bytes : List (Array UInt8)) (s : CPU) : Prop where
  loaded : Loaded (part base bytes) s.mem
  executable : CodeGrants bytes base s

theorem Text.kept {base : Addr} {bytes : List (Array UInt8)} {s t : CPU} {ι : Type}
    {family : Images ι} {events} (h : Text base bytes s)
    (path : Replay family s events t) : Text base bytes t := by
  have code (run : Replay family s events t) (loaded : Loaded (part base bytes) s.mem) :
      Loaded (part base bytes) t.mem := by
    clear h path
    induction run with
    | nil => exact loaded
    | step _ allowed _ ih => exact ih (loaded.after_step allowed)
  refine ⟨code path h.loaded, h.executable.align, ?_⟩
  rw [Arm64.Memory.canExec, allPerm_eq_of_perm path.keeps_permissions]
  exact h.executable.executable

private theorem part_index (a b c : List UInt8) (i : Nat) (fit : i < b.length) :
    (a ++ b ++ c)[a.length + i]! = b[i]! := by
  rw [getElem!_pos _ _ (by simp; omega), getElem!_pos b i fit,
    List.getElem_append_left (by simp; omega), List.getElem_append_right (by omega)]
  simp

theorem Text.sub {base : Addr} {bytes : List (Array UInt8)} {s : CPU}
    (h : Text base bytes s) (a b c : List (Array UInt8)) (split : bytes = a ++ b ++ c)
    (aligned : byteLength a % 2 = 0) :
    Text (base + BitVec.ofNat 64 (byteLength a)) b s := by
  subst bytes
  have bound (i : Nat) (fit : i < byteLength b) :
      byteLength a + i < byteLength (a ++ b ++ c) := by
    simp only [byteLength, List.flatMap_append, List.length_append] at *
    omega
  have start (i : Nat) : base + BitVec.ofNat 64 (byteLength a) + BitVec.ofNat 64 i =
      base + BitVec.ofNat 64 (byteLength a + i) := by rw [BitVec.ofNat_add, BitVec.add_assoc]
  constructor
  · constructor
    · intro r i fit
      have original := h.loaded.bytes () _ (bound i fit)
      simp only [part, start, List.flatMap_append] at original ⊢
      exact original.trans (part_index _ _ _ _ fit)
    · intro r i fit
      simp only [part, start]
      exact h.loaded.readOnly () _ (bound i fit)
  · constructor
    · have := h.executable.align
      rw [BitVec.toNat_add, BitVec.toNat_ofNat]
      omega
    · apply (allPerm_true_iff _ (·.x) _ _).2
      intro i fit
      rw [start]
      exact (allPerm_true_iff _ (·.x) _ _).1 h.executable.executable _ (bound i fit)

theorem Text.slice {base : Addr} {bytes : List (Array UInt8)} {s : CPU}
    (h : Text base bytes s) (n k off : Nat) (offset : byteLength (bytes.take n) = off) (even : off % 2 = 0) :
    Text (base + BitVec.ofNat 64 off) ((bytes.drop n).take k) s := by
  have eq : bytes = bytes.take n ++ (bytes.drop n).take k ++ (bytes.drop n).drop k := by
    rw [List.append_assoc, List.take_append_drop, List.take_append_drop]
  rw [← offset]
  apply h.sub _ _ _ eq
  rw [offset]; exact even

end Discv5.Imported.Secp256k1ECDH.RISCV64
