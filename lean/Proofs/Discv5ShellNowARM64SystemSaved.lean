import Proofs.Discv5ShellNowARM64SystemCall
import Proofs.Discv5BucketARM64Saved
import Proofs.Discv5ENREndpointARM64Steps

namespace Discv5.ShellNow.ARM64.System

open Arm64 Discv5.Baseline
open Discv5.Bucket.ARM64 (slot_second saveOrder savedBytes saved_pair write_bytes_preserves_read)
open Discv5.ENREndpoint.ARM64 (canRead_slice)

set_option maxHeartbeats 1000000

def saveMem (s : State) : Memory := s.mem.writeBytes (stack s) (savedBytes s 4)

theorem saved_values (s : State) {k : Nat} (bound : k < 4) :
    (saveMem s).read64 (Discv5.Bucket.ARM64.slot (stack s) (2*k)) = s.readReg64 (saveOrder k).1 ∧
    (saveMem s).read64 (Discv5.Bucket.ARM64.slot (stack s) (2*k+1)) = s.readReg64 (saveOrder k).2 := by
  let adjusted : State := {s with sp := stack s + 96#64}
  have sameBase : (Discv5.Bucket.ARM64.stack adjusted).base = stack s := by
    change stack s + 96#64 - 96#64 = _
    exact BitVec.add_sub_cancel _ _
  have sameSaved : savedBytes adjusted 4 = savedBytes s 4 := rfl
  have values := saved_pair adjusted 4 (by decide) bound
  dsimp only at values
  rw [sameBase, sameSaved] at values
  have slots : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 := by omega
  rcases slots with rfl | rfl | rfl | rfl <;> exact values

theorem saved_read {target : Target} {api : Address} {s : State} (entry : Entry target api s)
    (off width : Nat) (fit : off + width ≤ 64) :
    (saveMem s).canRead (stack s + BitVec.ofNat 64 off) width = true := by
  apply write_bytes_preserves_read
  exact canRead_slice s.mem (stack s) off width 64 fit (saved_stack_read entry)

def restoreMem (target : Target) (s : State) (value : Address) : Memory :=
  match target with
  | .macos => saveMem s
  | .windows => (saveMem s).write64 (output s) value

theorem restore_frame (target : Target) (s : State) (value : Address) : Frame s (restoreMem target s value) target := by
  cases target
  · exact output_frame s value
  · exact frame_saved s 4 (by decide)

theorem restore_read {target : Target} {api : Address} {s : State}
    (entry : Entry target api s) (value : Address) (off width : Nat) (fit : off + width ≤ 64) :
    (restoreMem target s value).canRead (stack s + BitVec.ofNat 64 off) width = true := by
  cases target
  · change ((saveMem s).write64 (output s) value).canRead _ _ = true
    rw [Discv5.Bucket.ARM64.write64_bytes]
    exact write_bytes_preserves_read _ _ _ _ _ (saved_read entry off width fit)
  · exact saved_read entry off width fit

theorem saved_outside_output {api : Address} {s : State} (entry : Entry .windows api s)
    (j : Nat) (fit : j < 64) :
    ¬ Discv5.ShellSockaddr.ARM64.Within (output s) 8 (stack s + BitVec.ofNat 64 j) := by
  rintro ⟨i, inside, equal⟩
  have lower := (show 80 ≤ s.sp.toNat from entry.lower)
  have noWrap (x : Nat) (hx : x < 64) : x < 2^64 := by omega
  have atOutput : (output s).toNat = s.sp.toNat - 80 := by
    rw [output_eq, BitVec.toNat_sub_of_le lower]
    rfl
  have atSaved : (stack s).toNat = s.sp.toNat - 64 := by
    unfold stack
    rw [BitVec.toNat_sub_of_le (stack_lower entry)]
    rfl
  have eq := congrArg BitVec.toNat equal
  simp only [BitVec.toNat_add, BitVec.toNat_ofNat] at eq
  rw [atOutput, atSaved, Nat.mod_eq_of_lt (noWrap j fit), Nat.mod_eq_of_lt (noWrap i (by omega)),
    Nat.mod_eq_of_lt (by have := s.sp.isLt; omega : s.sp.toNat - 64 + j < 2^64),
    Nat.mod_eq_of_lt (by have := s.sp.isLt; omega : s.sp.toNat - 80 + i < 2^64)] at eq
  omega

theorem restore_read64 {target : Target} {api : Address} {s : State}
    (entry : Entry target api s) (value : Address) (off : Nat) (fit : off + 8 ≤ 64) :
    (restoreMem target s value).read64 (stack s + BitVec.ofNat 64 off) =
      (saveMem s).read64 (stack s + BitVec.ofNat 64 off) := by
  cases target
  · apply Discv5.Bucket.ARM64.read64_write64_disjoint
    intro i inside
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]
    exact saved_outside_output entry (off+i) (by omega)
  · rfl

theorem start_restore {target : Target} {api : Address} {s : State} (c : Completion)
    (entry : Entry target api s) :
    (summary target api c s).mem = restoreMem target s c.value ∧ (summary target api c s).sp = stack s ∧
      (summary target api c s).status = .Running := by
  cases target <;> exact ⟨rfl,rfl,entry.running⟩

end Discv5.ShellNow.ARM64.System
