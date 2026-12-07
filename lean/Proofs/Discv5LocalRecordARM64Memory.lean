import Proofs.Discv5LocalRecordARM64Stack
import Proofs.Discv5ActionARM64Scalar
import Proofs.Discv5BucketARM64Replay

namespace Discv5.LocalRecord.ARM64

open Arm64 Discv5.Baseline
open Discv5.Bucket.ARM64 (Access offset_in pushed read32_agrees read64_same savedBytes saved_length write_bytes_preserves_read)
open Discv5.Copy.ARM64 (writeBytes_outside writeBytes_perm)
open Discv5.Action.ARM64 (write_permission group_span slice_write)

set_option Elab.async false
set_option maxRecDepth 6000

def Writable (s : State) (a : Address) : Prop := (stack s).Contains a ∨ (bufferLoan s).Contains a

structure Frame (s : State) (m : Memory) : Prop where
  outside : ∀ a, ¬Writable s a → m.cells a = s.mem.cells a
  perms : ∀ a, m.perm a = s.mem.perm a
  readable : ∀ a n, s.mem.canRead a n = true → m.canRead a n = true

theorem Frame.write {s : State} {m : Memory} (f : Frame s m) {a : Address} {n : Nat}
    (grant : s.mem.canWrite a n = true) : m.canWrite a n = true := by
  unfold Memory.canWrite
  rw [write_permission _ _ _ _ f.perms]
  exact grant

theorem Frame.store {s : State} {m : Memory} (f : Frame s m) (a : Address) (bytes : List (BitVec 8))
    (owns : ∀ i < bytes.length, Writable s (a + BitVec.ofNat 64 i)) : Frame s (m.writeBytes a bytes) := by
  refine ⟨?_, fun p => (writeBytes_perm _ _ p _).trans (f.perms p), ?_⟩
  · intro p outside
    have unchanged : (m.writeBytes a bytes).cells p = m.cells p := by
      apply writeBytes_outside
      rintro ⟨i, hi, rfl⟩
      exact outside (owns i hi)
    exact unchanged.trans (f.outside p outside)
  · intro p n grant
    exact write_bytes_preserves_read m a p bytes n (f.readable p n grant)

theorem pushed_mem (s : State) (n : Nat) : (pushed s n).mem = s.mem.writeBytes (stack s).base (savedBytes s n) := rfl

theorem pushed_frame {s : State} (entry : Entry s) : Frame s (pushed s 6).mem := by
  rw [pushed_mem]
  have base : Frame s s.mem := ⟨fun _ _ => rfl, fun _ => rfl, fun _ _ g => g⟩
  refine base.store _ _ ?_
  intro i hi
  rw [saved_length] at hi
  exact .inl (offset_in (stack_valid entry) hi)

theorem local_grant {s : State} {m : Memory} (entry : Entry s) (frame : Frame s m) (off width : Nat)
    (fit : off + width ≤ bufferSize s) : m.canWrite (bufferRoot s + BitVec.ofNat 64 off) width = true :=
  frame.write (slice_write s.mem _ _ _ _ entry.bufferWrite fit)

theorem original_image {s : State} {m : Memory} (entry : Entry s) (frame : Frame s m) : ImageLoaded s.pc m := by
  intro i
  obtain ⟨align, exec, word⟩ := entry.callerLoaded i
  refine ⟨align, ?_, ?_⟩
  · unfold Memory.canExec
    rw [write_permission _ _ _ _ frame.perms]
    exact exec
  · apply Eq.trans (read32_agrees (before := s.mem) ?_) word
    intro j hj
    have code := group_span entry.callerValid (offset := 4 * i.val) (width := 4)
      (by change 4 * i.val + 4 ≤ 124; have := i.isLt; omega) j hj
    apply frame.outside
    rintro (stack | out)
    · exact entry.stackApart (callerCode s) (by simp [inputs]) _ code stack
    · exact entry.bufferApart (callerCode s) (by simp) _ code out

theorem read_pushed_word {s : State} (entry : Entry s) {r : Region} (grant : r ∈ inputs s) (valid : r.Valid)
    (size : r.size = 8) : (pushed s 6).mem.read64 r.base = s.mem.read64 r.base := by
  rw [pushed_mem]
  apply read64_same
  intro i hi
  apply stack_prefix_outside entry (by rw [saved_length]; decide)
  intro inside
  exact entry.stackApart r (List.mem_cons_of_mem _ grant) _ (offset_in valid (by omega)) inside

end Discv5.LocalRecord.ARM64
