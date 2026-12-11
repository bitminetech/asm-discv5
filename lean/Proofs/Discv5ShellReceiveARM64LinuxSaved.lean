import Proofs.Discv5ShellReceiveARM64LinuxIdle

namespace Discv5.ShellReceive.ARM64.Linux

open Arm64 Discv5.Baseline
open Discv5.Bucket.ARM64 (slot saveOrder savedBytes saved_pair)

def Saved (s t : State) : Prop :=
  ∀ i < 64, t.mem.cells (localBase s + BitVec.ofNat 64 i) =
    (pushed s 4).mem.cells (localBase s + BitVec.ofNat 64 i)

theorem saved_pushes (s : State) : Saved s (pushed s 4) := fun _ _ => rfl

theorem saved_parked (s : State) : Saved s (parkedEvent s) := fun _ _ => rfl

theorem saved_after {s t u : State} (safe : Saved s t)
    (same : ∀ i < 64, u.mem.cells (localBase s + BitVec.ofNat 64 i) =
      t.mem.cells (localBase s + BitVec.ofNat 64 i)) : Saved s u :=
  fun i fit => (same i fit).trans (safe i fit)

theorem saved_in_frame {table socket deadline s} (e : Entry table socket deadline s) (i : Nat) (fit : i < 64) :
    (frame s).Contains (localBase s + BitVec.ofNat 64 i) := by
  have within := local_span e (off := 0) (width := 64) (by decide) i fit
  change (frame s).Contains (localBase s + 0#64 + BitVec.ofNat 64 i) at within
  rwa [BitVec.add_zero] at within

theorem saved_event_addr {table socket deadline s} (e : Entry table socket deadline s) (i : Nat) (fit : i < 64) :
    ¬ (eventStorage s).Contains (localBase s + BitVec.ofNat 64 i) :=
  e.outputApart _ (saved_in_frame e i fit)

private def shifted (s : State) : State := s.writeReg64 .sp (localBase s + 96#64)

private theorem shifted_base (s : State) : (Discv5.Bucket.ARM64.stack (shifted s)).base = localBase s := by
  change localBase s + 96#64 - 96#64 = localBase s
  exact BitVec.add_sub_cancel _ _

private theorem shifted_bytes (s : State) (n : Nat) : savedBytes (shifted s) n = savedBytes s n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [savedBytes, ih]
    congr 2 <;> first
      | rfl
      | (cases n with
        | zero => rfl
        | succ n => cases n with
          | zero => rfl
          | succ n => cases n with
            | zero => rfl
            | succ n => cases n with
              | zero => rfl
              | succ n => cases n <;> rfl)

theorem saved_words {s t : State} (saved : Saved s t) (k : Nat) (fit : k < 4) :
    t.mem.read64 (slot (localBase s) (2 * k)) = s.readReg64 (saveOrder k).1 ∧
    t.mem.read64 (slot (localBase s) (2 * k + 1)) = s.readReg64 (saveOrder k).2 := by
  have written := saved_pair (shifted s) 4 (by decide) (k := k) fit
  dsimp only at written
  rw [shifted_base, shifted_bytes] at written
  have regs : (shifted s).readReg64 (saveOrder k).1 = s.readReg64 (saveOrder k).1 ∧
      (shifted s).readReg64 (saveOrder k).2 = s.readReg64 (saveOrder k).2 := by
    have cases : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 := by omega
    rcases cases with rfl | rfl | rfl | rfl <;> exact ⟨rfl, rfl⟩
  have same (j : Nat) (fits : j < 8) :
      t.mem.read64 (slot (localBase s) j) = (pushed s 4).mem.read64 (slot (localBase s) j) := by
    apply Discv5.ENREndpoint.ARM64.read64_same
    intro i inside
    rw [slot, BitVec.add_assoc, ← BitVec.ofNat_add]
    exact saved (8 * j + i) (by omega)
  have left := same (2 * k) (by omega)
  have right := same (2 * k + 1) (by omega)
  dsimp only [pushed, State.setMem, State.writeReg64, State.setPC] at left right
  dsimp only [shifted, State.writeReg64] at written
  exact ⟨left.trans (written.1.trans regs.1), right.trans (written.2.trans regs.2)⟩

theorem restored_abi {s t : State} (saved : Saved s t) (stack : t.sp = localBase s) :
    (returnState t).sp = s.sp ∧ (returnState t).pc = continuation s ∧
    (returnState t).readReg64 .x0 = 0 ∧
    (returnState t).readReg64 (.gpr 19) = s.readReg64 (.gpr 19) ∧
    (returnState t).readReg64 (.gpr 20) = s.readReg64 (.gpr 20) ∧
    (returnState t).readReg64 (.gpr 21) = s.readReg64 (.gpr 21) ∧
    (returnState t).readReg64 (.gpr 22) = s.readReg64 (.gpr 22) ∧
    (returnState t).readReg64 (.gpr 23) = s.readReg64 (.gpr 23) ∧
    (returnState t).readReg64 (.gpr 24) = s.readReg64 (.gpr 24) ∧
    (returnState t).readReg64 (.gpr 29) = s.readReg64 (.gpr 29) ∧
    (returnState t).readReg64 .lr = s.readReg64 .lr := by
  obtain ⟨frameWord, linkWord⟩ := saved_words saved 0 (by decide)
  obtain ⟨x19, x20⟩ := saved_words saved 1 (by decide)
  obtain ⟨x21, x22⟩ := saved_words saved 2 (by decide)
  obtain ⟨x23, x24⟩ := saved_words saved 3 (by decide)
  change t.mem.read64 (localBase s + 0#64) = _ at frameWord
  rw [BitVec.add_zero] at frameWord
  have restoredSp : (returnState t).sp = s.sp := by
    change t.sp + 224#64 = s.sp
    rw [stack]
    exact BitVec.sub_add_cancel _ _
  refine ⟨restoredSp, ?_, rfl, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · change t.mem.read64 (t.sp + 8#64) = continuation s
    rw [stack]
    exact linkWord
  · change t.mem.read64 (t.sp + 16#64) = _
    rw [stack]
    exact x19
  · change t.mem.read64 (t.sp + 16#64 + 8#64) = _
    rw [stack, BitVec.add_assoc]
    exact x20
  · change t.mem.read64 (t.sp + 32#64) = _
    rw [stack]
    exact x21
  · change t.mem.read64 (t.sp + 32#64 + 8#64) = _
    rw [stack, BitVec.add_assoc]
    exact x22
  · change t.mem.read64 (t.sp + 48#64) = _
    rw [stack]
    exact x23
  · change t.mem.read64 (t.sp + 48#64 + 8#64) = _
    rw [stack, BitVec.add_assoc]
    exact x24
  · change t.mem.read64 t.sp = _
    rw [stack]
    exact frameWord
  · change t.mem.read64 (t.sp + 8#64) = _
    rw [stack]
    exact linkWord


private theorem saved_separate (s : State) {i off j : Nat} (fit : i < 64) (after : 64 ≤ off)
    (limit : off + j < 224) :
    localBase s + BitVec.ofNat 64 i ≠ localBase s + BitVec.ofNat 64 off + BitVec.ofNat 64 j := by
  intro same
  rw [BitVec.add_assoc, ← BitVec.ofNat_add] at same
  have index := congrArg BitVec.toNat ((BitVec.add_right_inj (localBase s)).mp same)
  rw [BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : i < 2^64),
    Nat.mod_eq_of_lt (by omega : off + j < 2^64)] at index
  omega

theorem saved_not_scratch {s : State} {i off width : Nat} (fit : i < 64)
    (after : 64 ≤ off) (limit : off + width ≤ 224) :
    ¬ Discv5.ShellSockaddr.ARM64.Within (localBase s + BitVec.ofNat 64 off) width
      (localBase s + BitVec.ofNat 64 i) := by
  rintro ⟨j, inside, address⟩
  exact saved_separate s fit after (by omega) address

theorem saved_not_clock {s : State} {i : Nat} (fit : i < 64) :
    ¬ Discv5.ShellSockaddr.ARM64.Within (frame s).base 16 (localBase s + BitVec.ofNat 64 i) := by
  rintro ⟨j, inside, address⟩
  rw [local_start, BitVec.add_assoc] at address
  change (frame s).base + (BitVec.ofNat 64 16 + BitVec.ofNat 64 i) =
    (frame s).base + BitVec.ofNat 64 j at address
  rw [← BitVec.ofNat_add] at address
  have index := congrArg BitVec.toNat ((BitVec.add_right_inj (frame s).base).mp address)
  rw [BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : 16 + i < 2^64),
    Nat.mod_eq_of_lt (by omega : j < 2^64)] at index
  omega

theorem saved_clock {s t u : State} (saved : Saved s t)
    (clock : ∀ a, ¬ Discv5.ShellSockaddr.ARM64.Within (frame s).base 16 a → u.mem.cells a = t.mem.cells a) :
    Saved s u :=
  saved_after saved (fun _ fit => clock _ (saved_not_clock fit))

theorem saved_event {table socket deadline s t u} (e : Entry table socket deadline s)
    (saved : Saved s t) (writes : ∀ a, ¬ (eventStorage s).Contains a → u.mem.cells a = t.mem.cells a) :
    Saved s u :=
  saved_after saved (fun i fit => writes _ (saved_event_addr e i fit))

theorem saved_local64 {s t : State} (saved : Saved s t) {off : Nat}
    (after : 64 ≤ off) (limit : off + 8 ≤ 224) (value : Address) :
    Saved s (t.setMem (t.mem.write64 (localBase s + BitVec.ofNat 64 off) value)) := by
  apply saved_after saved
  intro i fit
  exact Discv5.Bucket.ARM64.write64_outside _ _ _ _ (saved_not_scratch fit after limit)

theorem saved_local32 {s t : State} (saved : Saved s t) {off : Nat}
    (after : 64 ≤ off) (limit : off + 4 ≤ 224) (value : BitVec 32) :
    Saved s (t.setMem (t.mem.write32 (localBase s + BitVec.ofNat 64 off) value)) := by
  apply saved_after saved
  intro i fit
  change (t.mem.write32 _ value).cells _ = _
  rw [Discv5.ENREndpoint.ARM64.write32_bytes]
  exact Discv5.Copy.ARM64.writeBytes_outside _ _ _ _ (by
    rintro ⟨j, inside, location⟩
    exact saved_not_scratch (width := 4) fit after limit ⟨j, inside, location⟩)

theorem saved_same_memory {s t u : State} (same : t.mem = u.mem) (safe : Saved s t) : Saved s u := by
  unfold Saved at *
  rw [← same]
  exact safe

end Discv5.ShellReceive.ARM64.Linux
