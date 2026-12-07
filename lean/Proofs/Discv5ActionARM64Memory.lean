import Proofs.Discv5ActionARM64

namespace Discv5.Action.ARM64

open Arm64 Discv5.Baseline
open Discv5.Bucket.ARM64 (offset_in read32_agrees read_from_byte_grants write_bytes_preserves_read)
open Discv5.Copy.ARM64 (writeBytes_outside writeBytes_perm)
open Discv5.Zero.ARM64 (allPerm_split)

def allocated (s : State) (a : Address) : Prop := (frame s).Contains a ∨ (loan s).Contains a

structure MemoryFrame (s : State) (m : Memory) : Prop where
  outside : ∀ a, ¬ allocated s a → m.cells a = s.mem.cells a
  permissions : ∀ a, m.perm a = s.mem.perm a
  readable : ∀ a n, s.mem.canRead a n = true → m.canRead a n = true

theorem write_permission (m : Memory) (p : Option Perm → Bool) (a : Address) (n : Nat)
    {before : Memory} (has : ∀ a, m.perm a = before.perm a) :
    m.allPerm p a n = before.allPerm p a n := by
  induction n generalizing a with
  | zero => rfl
  | succ n ih => simp only [Memory.allPerm, has, ih]

theorem MemoryFrame.refl (s : State) : MemoryFrame s s.mem := ⟨fun _ _ => rfl, fun _ => rfl, fun _ _ h => h⟩

theorem MemoryFrame.write {s : State} {m : Memory} (frame : MemoryFrame s m) (address : Address)
    (bytes : List (BitVec 8)) (inside : ∀ i < bytes.length, allocated s (address + BitVec.ofNat 64 i)) :
    MemoryFrame s (m.writeBytes address bytes) := by
  refine ⟨?_, fun a => (writeBytes_perm m address a bytes).trans (frame.permissions a), ?_⟩
  · intro a apart
    have unchanged : (m.writeBytes address bytes).cells a = m.cells a := by
      apply writeBytes_outside
      rintro ⟨i, openByte, rfl⟩
      exact apart (inside i openByte)
    exact unchanged.trans (frame.outside a apart)
  · intro a n grant
    exact write_bytes_preserves_read m address a bytes n (frame.readable a n grant)

theorem slice_write (m : Memory) (base : Address) (length off width : Nat)
    (grant : m.canWrite base length = true) (fit : off + width ≤ length) :
    m.canWrite (base + BitVec.ofNat 64 off) width = true := by
  unfold Memory.canWrite at grant ⊢
  have split : length = off + (width + (length - off - width)) := by omega
  rw [split, allPerm_split (p := off)] at grant
  have rest := (Bool.and_eq_true_iff.mp grant).2
  rw [allPerm_split (p := width)] at rest
  exact (Bool.and_eq_true_iff.mp rest).1

theorem borrow_valid {actual : Nat} {s : State} (entry : Entry actual s) : (loan s).Valid := by
  unfold loan
  rw [entry.sizeHeader]
  exact entry.bufferValid

theorem MemoryFrame.caller_image {actual : Nat} {s : State} {m : Memory} (entry : Entry actual s)
    (current : MemoryFrame s m) : ImageLoaded s.pc m := by
  intro i
  obtain ⟨align, exec, word⟩ := entry.callerImage i
  refine ⟨align, ?_, ?_⟩
  · unfold Memory.canExec at exec ⊢
    rw [write_permission _ _ _ _ current.permissions]
    exact exec
  · apply Eq.trans (read32_agrees (before := s.mem) ?_) word
    intro j fit
    apply current.outside
    have belongs := group_span entry.callerValid (offset := 4 * i.val) (width := 4)
      (by have := i.isLt; change 4 * i.val + 4 ≤ 140; omega) j fit
    exact fun claimed => claimed.elim (fun h => (entry.frameApart _ h).1 belongs)
      (fun h => (entry.bufferApart _ h).1 belongs)

theorem MemoryFrame.child_image {actual : Nat} {s : State} {m : Memory} (entry : Entry actual s)
    (current : MemoryFrame s m) : Discv5.Zero.ARM64.ImageLoaded (childBase s.pc) m := by
  intro i
  obtain ⟨align, exec, word⟩ := entry.calleeImage i
  refine ⟨align, ?_, ?_⟩
  · unfold Memory.canExec at exec ⊢
    rw [write_permission _ _ _ _ current.permissions]
    exact exec
  · apply Eq.trans (read32_agrees (before := s.mem) ?_) word
    intro j fit
    apply current.outside
    have belongs := group_span entry.childValid (offset := 4 * i.val) (width := 4)
      (by have := i.isLt; change 4 * i.val + 4 ≤ 40; omega) j fit
    exact fun claimed => claimed.elim (fun h => (entry.frameApart _ h).2.1 belongs)
      (fun h => (entry.bufferApart _ h).2.1 belongs)

theorem MemoryFrame.stack_write {actual : Nat} {s : State} {m : Memory} (entry : Entry actual s)
    (current : MemoryFrame s m) (off width : Nat) (fit : off + width ≤ 96) :
    m.canWrite ((frame s).base + BitVec.ofNat 64 off) width = true := by
  unfold Memory.canWrite
  rw [write_permission _ _ _ _ current.permissions]
  exact slice_write s.mem _ 96 off width entry.stackWritable fit

theorem MemoryFrame.stack_read {actual : Nat} {s : State} {m : Memory} (entry : Entry actual s)
    (current : MemoryFrame s m) (off width : Nat) (fit : off + width ≤ 96) :
    m.canRead ((frame s).base + BitVec.ofNat 64 off) width = true := by
  apply current.readable
  apply read_from_byte_grants
  intro i bound
  rw [BitVec.add_assoc, ← BitVec.ofNat_add]
  exact entry.stackReadable _ (by omega)

end Discv5.Action.ARM64
