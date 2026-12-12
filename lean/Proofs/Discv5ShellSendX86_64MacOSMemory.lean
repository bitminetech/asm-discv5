import Proofs.Discv5ShellSendX86_64MacOSEntry
import Proofs.Discv5BucketX86_64Prologue

namespace Discv5.ShellSend.X86_64.MacOS

open X86 Discv5.Baseline
open Discv5.Zero.X86_64 (Grants)
open Discv5.ShellSend.X86_64.Linux (frame returnSlot context actionRegion eventRegion)
open Discv5.Bucket.X86_64 (writeN_outside read_word_unchanged spillAddress spills offset_in)
open Discv5.ShellSockaddr.X86_64 (shift_span)

theorem stack_span {api} {g : Grants} {table socket action s}
    (e : ScopedEntry api g table socket action s) {n off i : Nat}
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

theorem write_word_frame {api} {s t : Cpu} {base value : Val}
    (f : Frame api s t) (inside : ∀ i < 8, mayWrite api s (base + BitVec.ofNat 64 i)) :
    ∀ a, ¬mayWrite api s a → (t.mem.writeSize .q base value).read a = s.mem.read a := by
  intro a outside
  change (t.mem.writeN base value 8).read a = s.mem.read a
  rw [writeN_outside, f a outside]
  intro i fit same
  exact outside (same ▸ inside i fit)

theorem spill_span {api} {g : Grants} {table socket action s}
    (entry : ScopedEntry api g table socket action s) {n i : Nat} (positive : 0 < n) (fit : n ≤ 24) (byte : i < 8) :
    (frame s.regs.rsp).Contains (spillAddress s n + BitVec.ofNat 64 i) := by
  simpa only [spillAddress, BitVec.add_zero] using
    stack_span entry (n := 8 * n) (off := 0) (i := i) (by omega) (by omega)

theorem spill_frame {api} {g : Grants} {table socket action s}
    (entry : ScopedEntry api g table socket action s) (n : Nat) (fit : n ≤ 6) (a : Val) (outside : ¬mayWrite api s a) :
    (spills s n).read a = s.mem.read a := by
  induction n with
  | zero => rfl
  | succ n ih =>
    unfold spills Mem.writeSize
    rw [writeN_outside, ih (by omega)]
    intro j hj equal
    exact outside (equal ▸ .inl (spill_span entry (by omega) (by omega) hj))

theorem context_word {api g table socket act s t} (entry : ScopedEntry api g table socket act s)
    (stable : Frame api s t) (off : Nat) (fit : off + 8 ≤ 64) :
    t.mem.readSize .q (s.regs.rdi + BitVec.ofNat 64 off) =
      s.mem.readSize .q (s.regs.rdi + BitVec.ofNat 64 off) := by
  have member : context s ∈ inputRegions s act := by simp [inputRegions]
  have valid := entry.dataValid _ (List.mem_append_left _ member)
  apply read_word_unchanged
  intro i byte
  exact stable _ (entry.stable _ (List.mem_append_right _ member) _ (shift_span valid fit i byte))

theorem action_word {api g table socket act s t} (entry : ScopedEntry api g table socket act s)
    (stable : Frame api s t) (off : Nat) (fit : off + 8 ≤ (actionRegion s act).size) :
    t.mem.readSize .q (s.regs.rsi + BitVec.ofNat 64 off) =
      s.mem.readSize .q (s.regs.rsi + BitVec.ofNat 64 off) := by
  have member : actionRegion s act ∈ inputRegions s act := by simp [inputRegions]
  have valid := entry.dataValid _ (List.mem_append_left _ member)
  have base : (actionRegion s act).base = s.regs.rsi := by cases act <;> rfl
  apply read_word_unchanged
  intro i byte
  apply stable _
  apply entry.stable _ (List.mem_append_right _ member)
  simpa only [base] using shift_span valid fit i byte

theorem return_word {api g table socket act s t} (entry : ScopedEntry api g table socket act s)
    (stable : Frame api s t) : t.mem.readSize .q s.regs.rsp = continuation s := by
  have member : returnSlot s.regs.rsp ∈ inputRegions s act := by simp [inputRegions]
  have valid := entry.dataValid _ (List.mem_append_left _ member)
  apply read_word_unchanged
  intro i byte
  apply stable _
  exact entry.stable _ (List.mem_append_right _ member) _ (offset_in valid byte)

end Discv5.ShellSend.X86_64.MacOS
