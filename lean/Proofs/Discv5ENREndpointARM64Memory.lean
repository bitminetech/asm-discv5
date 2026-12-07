import Proofs.Discv5ENREndpointARM64
import Proofs.Discv5BucketARM64Memory

namespace Discv5.ENREndpoint.ARM64

open Arm64
open Discv5.Zero.ARM64 (Within)
open Discv5.Copy.ARM64 (writeBytes_outside writeBytes_perm)
open Discv5.Bucket.ARM64 (write64_bytes wordBytes)

def Frame (out : Addr) (initial final : Memory) : Prop :=
  (∀ a, ¬Within out 32 a → final.cells a = initial.cells a) ∧
    ∀ a, final.perm a = initial.perm a

theorem Frame.refl (out : Addr) (m : Memory) : Frame out m m :=
  ⟨fun _ _ => rfl, fun _ => rfl⟩

theorem Frame.trans {out : Addr} {a b c : Memory} (left : Frame out a b) (right : Frame out b c) :
    Frame out a c :=
  ⟨fun x denied => (right.1 x denied).trans (left.1 x denied), fun x => (right.2 x).trans (left.2 x)⟩

theorem slice_inside {p a : Addr} {first n length : Nat} (fit : first + n ≤ length)
    (found : Within (p + BitVec.ofNat 64 first) n a) : Within p length a := by
  obtain ⟨offset, bound, eq⟩ := found
  refine ⟨first + offset, by omega, ?_⟩
  rw [BitVec.ofNat_add, ← BitVec.add_assoc]
  exact eq

theorem Frame.write {base : Addr} (m : Memory) (off : Nat) (bytes : List (BitVec 8))
    (fit : off + bytes.length ≤ 32) :
    Frame base m (m.writeBytes (base + BitVec.ofNat 64 off) bytes) := by
  refine ⟨?_, fun a => writeBytes_perm m _ a bytes⟩
  intro x outside
  exact writeBytes_outside m _ x bytes fun near => outside (slice_inside fit near)

def word32Bytes (v : BitVec 32) : List (BitVec 8) :=
  [v.extractLsb' 0 8, v.extractLsb' 8 8, v.extractLsb' 16 8, v.extractLsb' 24 8]

theorem write32_bytes (m : Memory) (p : Addr) (v : BitVec 32) :
    m.write32 p v = m.writeBytes p (word32Bytes v) := by
  simp only [Memory.write32, word32Bytes, Memory.writeBytes, BitVec.add_zero]
  repeat rw [BitVec.add_assoc]
  rfl

theorem Frame.write64 {base : Addr} (m : Memory) (off : Nat) (v : Addr) (fit : off + 8 ≤ 32) :
    Frame base m (m.write64 (base + BitVec.ofNat 64 off) v) := by
  rw [write64_bytes]
  exact Frame.write m off (wordBytes v) fit

theorem Frame.write32 {base : Addr} (m : Memory) (off : Nat) (v : BitVec 32) (fit : off + 4 ≤ 32) :
    Frame base m (m.write32 (base + BitVec.ofNat 64 off) v) := by
  rw [write32_bytes]
  exact Frame.write m off (word32Bytes v) fit

theorem cells_tail {a : Addr} {width : Nat} {m n : Memory}
    (same : ∀ k < width + 1, n.cells (a + BitVec.ofNat 64 k) = m.cells (a + BitVec.ofNat 64 k)) :
    ∀ k < width, n.cells (a + 1#64 + BitVec.ofNat 64 k) = m.cells (a + 1#64 + BitVec.ofNat 64 k) := by
  intro k bound
  rw [BitVec.add_assoc, show 1#64 = BitVec.ofNat 64 1 from rfl, ← BitVec.ofNat_add]
  exact same _ (by omega)

theorem allPerm_same {m n : Memory} (p : Option Perm → Bool) (a : Addr) (width : Nat)
    (same : ∀ k < width, n.cells (a + BitVec.ofNat 64 k) = m.cells (a + BitVec.ofNat 64 k)) :
    n.allPerm p a width = m.allPerm p a width := by
  induction width generalizing a with
  | zero => rfl
  | succ width ih =>
    have first : n.cells a = m.cells a := by simpa using same 0 (by omega)
    simp only [Memory.allPerm, ih (a + 1#64) (cells_tail same), Memory.perm, first]

theorem noLazy_same {m n : Memory} (a : Addr) (width : Nat)
    (same : ∀ k < width, n.cells (a + BitVec.ofNat 64 k) = m.cells (a + BitVec.ofNat 64 k)) :
    n.allNoLazyFree a width = m.allNoLazyFree a width := by
  induction width generalizing a with
  | zero => rfl
  | succ width ih =>
    have first : n.cells a = m.cells a := by simpa using same 0 (by omega)
    simp only [Memory.allNoLazyFree, ih (a + 1#64) (cells_tail same), Memory.isLazyFree, first]

theorem canRead_same {m n : Memory} (a : Addr) (width : Nat)
    (same : ∀ k < width, n.cells (a + BitVec.ofNat 64 k) = m.cells (a + BitVec.ofNat 64 k)) :
    n.canRead a width = m.canRead a width := by
  simp only [Memory.canRead, allPerm_same _ _ _ same, noLazy_same _ _ same]

theorem canWrite_frame {out a : Addr} {m n : Memory} (frame : Frame out m n) (width : Nat) :
    n.canWrite a width = m.canWrite a width := by
  unfold Memory.canWrite
  induction width generalizing a with
  | zero => rfl
  | succ n ih => simp only [Memory.allPerm, frame.2, ih]

theorem read32_same {m n : Memory} (a : Addr)
    (same : ∀ k < 4, n.cells (a + BitVec.ofNat 64 k) = m.cells (a + BitVec.ofNat 64 k)) :
    n.read32 a = m.read32 a := by
  simp only [Memory.read32, Memory.read8]
  rw [same 0 (by decide), same 1 (by decide), same 2 (by decide), same 3 (by decide)]

theorem read64_same {m n : Memory} (a : Addr)
    (same : ∀ k < 8, n.cells (a + BitVec.ofNat 64 k) = m.cells (a + BitVec.ofNat 64 k)) :
    n.read64 a = m.read64 a := by
  simp only [Memory.read64, Memory.read8]
  rw [same 0 (by decide), same 1 (by decide), same 2 (by decide), same 3 (by decide),
    same 4 (by decide), same 5 (by decide), same 6 (by decide), same 7 (by decide)]

theorem Frame.image {out base : Addr} {m n : Memory} (frame : Frame out m n)
    (apart : ∀ a, Within base 124 a → ¬Within out 32 a) (image : ImageLoaded base m) :
    ImageLoaded base n := by
  intro i
  obtain ⟨aligned, executable, code⟩ := image i
  have same (k : Nat) (fits : k < 4) :
      n.cells (sitePC base i + BitVec.ofNat 64 k) = m.cells (sitePC base i + BitVec.ofNat 64 k) := by
    apply frame.1
    apply apart
    apply slice_inside (first := 4 * i.val) (n := 4) (by have fit := i.isLt; omega)
    exact ⟨k, fits, rfl⟩
  exact ⟨aligned, (allPerm_same _ _ _ same).trans executable, (read32_same _ same).trans code⟩

end Discv5.ENREndpoint.ARM64
