import Proofs.Discv5ShellSendX86_64LinuxReplay
import Proofs.Discv5BucketX86_64Prologue
import Proofs.Discv5ShellSockaddrX86_64Fetch

namespace Discv5.ShellSend.X86_64.Linux

open X86 Discv5.Baseline
open Discv5.Zero.X86_64 (Grants)
open Discv5.Bucket.X86_64 (writeN_outside read_word_unchanged spillAddress spills)
open Discv5.ShellSockaddr.X86_64 (shift_span)

theorem stack_span {g : Grants} {table socket action s}
    (e : Entry g table socket action s) {n off i : Nat}
    (room : n ≤ 192) (fit : off + i < n) :
    (frame s.regs.rsp).Contains (s.regs.rsp - BitVec.ofNat 64 n + BitVec.ofNat 64 off + BitVec.ofNat 64 i) := by
  have enough := e.stackRoom
  have max := s.regs.rsp.isLt
  have limb : (BitVec.ofNat 64 n).toNat = n := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  have offsetNat : (BitVec.ofNat 64 (off + i)).toNat = off + i := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  have base : (s.regs.rsp - 192#64).toNat = s.regs.rsp.toNat - 192 :=
    BitVec.toNat_sub_of_le enough
  have target : (s.regs.rsp - BitVec.ofNat 64 n + BitVec.ofNat 64 off +
      BitVec.ofNat 64 i).toNat = s.regs.rsp.toNat - n + (off + i) := by
    rw [BitVec.add_assoc, ← BitVec.ofNat_add, BitVec.toNat_add,
      BitVec.toNat_sub_of_le (by change (BitVec.ofNat 64 n).toNat ≤ s.regs.rsp.toNat; rw [limb]; omega), limb, offsetNat, Nat.mod_eq_of_lt (by omega)]
  change (s.regs.rsp - 192#64).toNat ≤ _ ∧
    _ < (s.regs.rsp - 192#64).toNat + 192
  rw [base, target]
  omega

theorem write_word_frame {s t : Cpu} {base value : Val}
    (f : Frame s t) (inside : ∀ i < 8, writes s (base + BitVec.ofNat 64 i)) :
    ∀ a, ¬writes s a → (t.mem.writeSize .q base value).read a = s.mem.read a := by
  intro a outside
  change (t.mem.writeN base value 8).read a = s.mem.read a
  rw [writeN_outside, f a outside]
  intro i fit same
  exact outside (same ▸ inside i fit)

theorem spill_span {g : Grants} {table socket action s}
    (entry : Entry g table socket action s) {n i : Nat} (positive : 0 < n) (fit : n ≤ 24) (byte : i < 8) :
    (frame s.regs.rsp).Contains (spillAddress s n + BitVec.ofNat 64 i) := by
  simpa only [spillAddress, BitVec.add_zero] using
    stack_span entry (n := 8 * n) (off := 0) (i := i) (by omega) (by omega)

theorem spill_frame {g : Grants} {table socket action s}
    (entry : Entry g table socket action s) (n : Nat) (fit : n ≤ 6) (a : Val) (outside : ¬writes s a) :
    (spills s n).read a = s.mem.read a := by
  induction n with
  | zero => rfl
  | succ n ih =>
    unfold spills Mem.writeSize
    rw [writeN_outside, ih (by omega)]
    intro j hj equal
    exact outside (equal ▸ .inl (spill_span entry (by omega) (by omega) hj))

theorem reads_outside {g : Grants} {table socket action s}
    (e : Entry g table socket action s) (a : Val)
    (located : (returnSlot s.regs.rsp).Contains a ∨ (context s).Contains a ∨
      (actionRegion s action).Contains a) : ¬writes s a := by
  rcases located with h | h | h <;> rintro (inFrame | inEvent)
  · exact (e.readsApart _ (by simp)).1 _ h inFrame
  · exact (e.readsApart _ (by simp)).2 _ h inEvent
  · exact (e.readsApart _ (by simp)).1 _ h inFrame
  · exact (e.readsApart _ (by simp)).2 _ h inEvent
  · exact (e.readsApart _ (by simp)).1 _ h inFrame
  · exact (e.readsApart _ (by simp)).2 _ h inEvent

theorem word_stable {s t : Cpu} (frame : Frame s t) (base : Val)
    (outside : ∀ i < 8, ¬writes s (base + BitVec.ofNat 64 i)) :
    t.mem.readSize .q base = s.mem.readSize .q base :=
  read_word_unchanged base (fun i h => frame _ (outside i h))

theorem return_word {g : Grants} {table socket action s t}
    (e : Entry g table socket action s) (frame : Frame s t) :
    t.mem.readSize .q s.regs.rsp = continuation s := by
  apply word_stable frame
  intro i fit
  exact reads_outside e _ (.inl (Discv5.Bucket.X86_64.offset_in (e.regionsValid _ (by simp)) fit))

theorem context_word {g : Grants} {table socket action s t}
    (e : Entry g table socket action s) (frame : Frame s t) (off : Nat) (fit : off + 8 ≤ 64) :
    t.mem.readSize .q (s.regs.rdi + BitVec.ofNat 64 off) =
      s.mem.readSize .q (s.regs.rdi + BitVec.ofNat 64 off) := by
  apply word_stable frame
  intro i byte
  exact reads_outside e _ (.inr (.inl (shift_span (r := context s) (e.regionsValid _ (by simp)) fit i byte)))

theorem action_word {g : Grants} {table socket action s t}
    (e : Entry g table socket action s) (frame : Frame s t) (off : Nat)
    (fit : off + 8 ≤ (actionRegion s action).size) :
    t.mem.readSize .q (s.regs.rsi + BitVec.ofNat 64 off) =
      s.mem.readSize .q (s.regs.rsi + BitVec.ofNat 64 off) := by
  apply word_stable frame
  intro i byte
  have base (a : Action) : (actionRegion s a).base = s.regs.rsi := by cases a <;> rfl
  apply reads_outside e _ (.inr (.inr ?_))
  simpa only [base action] using
    shift_span (r := actionRegion s action) (e.regionsValid _ (by simp)) fit i byte

end Discv5.ShellSend.X86_64.Linux
