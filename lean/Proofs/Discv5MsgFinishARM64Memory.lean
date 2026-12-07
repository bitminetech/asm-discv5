import Proofs.Discv5MsgFinishARM64Stack

namespace Discv5.MsgFinish.ARM64

open Arm64 Discv5.Baseline
open Discv5.Bucket.ARM64 (offset_in read32_agrees write_bytes_preserves_read)
open Discv5.Copy.ARM64 (writeBytes_outside writeBytes_allPerm)

set_option maxRecDepth 4096

theorem source_nat {s : State} (entry : Entry s) :
    (source s).toNat = (scratch s).toNat + payloadOffset := by
  unfold source
  rw [BitVec.toNat_add]
  change ((scratch s).toNat + 11016) % 2^64 = _
  have h := entry.inputBound
  change (scratch s).toNat + 11016 + (length s).toNat < 2^64 at h
  rw [Nat.mod_eq_of_lt (by omega)]
  rfl

theorem destination_nat {s : State} (entry : Entry s) :
    (destination s).toNat = (scratch s).toNat + messageOffset := by
  unfold destination
  rw [BitVec.toNat_add]
  change ((scratch s).toNat + 5472) % 2^64 = _
  have h := entry.inputBound
  change (scratch s).toNat + 11016 + (length s).toNat < 2^64 at h
  rw [Nat.mod_eq_of_lt (by omega)]
  rfl

theorem input_valid {s : State} (entry : Entry s) : (input s).Valid := by
  change (source s).toNat + (length s).toNat ≤ 2^64
  rw [source_nat entry]
  exact Nat.le_of_lt entry.inputBound

theorem output_capacity {s : State} (entry : Entry s) : (output s).size ≤ 1304 := by
  have h := entry.lengthFits.2
  change 1 + (header (BitVec.ofNat 64 (length s).toNat)).length + (length s).toNat ≤ 1280 at h
  rw [BitVec.ofNat_toNat, BitVec.setWidth_eq] at h
  change 24 + 1 + (header (length s)).length + (length s).toNat ≤ 1304
  omega

theorem output_nowrap {s : State} (entry : Entry s) :
    (output s).base.toNat + (output s).size < 2^64 := by
  change (destination s).toNat + (output s).size < 2^64
  rw [destination_nat entry]
  have span := output_capacity entry
  have h := entry.inputBound
  change (scratch s).toNat + 11016 + (length s).toNat < 2^64 at h
  change (scratch s).toNat + 5472 + (output s).size < 2^64
  omega

theorem output_valid {s : State} (entry : Entry s) : (output s).Valid :=
  Nat.le_of_lt (output_nowrap entry)

theorem input_output_disjoint {s : State} (entry : Entry s) : (input s).Disjoint (output s) := by
  intro a i o
  change (source s).toNat ≤ a.toNat ∧ a.toNat < _ at i
  change (destination s).toNat ≤ a.toNat ∧ a.toNat < (destination s).toNat + (output s).size at o
  have cap := output_capacity entry
  rw [source_nat entry] at i
  rw [destination_nat entry] at o
  change (scratch s).toNat + 11016 ≤ a.toNat ∧ _ at i
  change (scratch s).toNat + 5472 ≤ a.toNat ∧ a.toNat < (scratch s).toNat + 5472 + (output s).size at o
  omega

structure MemFrame (initial : State) (current : Memory) : Prop where
  write : ∀ a n, current.canWrite a n = initial.mem.canWrite a n
  read : ∀ a n, initial.mem.canRead a n = true → current.canRead a n = true
  execute : ∀ a n, current.canExec a n = initial.mem.canExec a n
  outside : ∀ a, ¬ (stack initial).Contains a → ¬ (output initial).Contains a →
    current.cells a = initial.mem.cells a

theorem MemFrame.refl (s : State) : MemFrame s s.mem :=
  ⟨fun _ _ => rfl, fun _ _ h => h, fun _ _ => rfl, fun _ _ _ => rfl⟩

theorem MemFrame.writeBytes {s : State} {m : Memory} {address : Address} {bytes : List (BitVec 8)}
    (frame : MemFrame s m)
    (loan : ∀ i < bytes.length, (stack s).Contains (address + BitVec.ofNat 64 i) ∨
      (output s).Contains (address + BitVec.ofNat 64 i)) :
    MemFrame s (m.writeBytes address bytes) := by
  refine ⟨fun a n => ?_, fun a n => ?_, fun a n => ?_, ?_⟩
  · unfold Memory.canWrite
    rw [writeBytes_allPerm]
    exact frame.write a n
  · intro grant
    exact write_bytes_preserves_read m address a bytes n (frame.read a n grant)
  · unfold Memory.canExec
    rw [writeBytes_allPerm]
    exact frame.execute a n
  · intro a outsideStack outsideOutput
    rw [writeBytes_outside _ _ _ _ (by
      rintro ⟨i, inBytes, rfl⟩
      exact (loan i inBytes).elim outsideStack outsideOutput)]
    exact frame.outside a outsideStack outsideOutput

theorem caller_live {s : State} {m : Memory} (entry : Entry s) (frame : MemFrame s m) :
    ImageLoaded s.pc m := by
  intro i
  obtain ⟨aligned, exec, word⟩ := entry.callerImage i
  refine ⟨aligned, (frame.execute _ _).trans exec, ?_⟩
  apply Eq.trans (read32_agrees (before := s.mem) ?_) word
  intro j hj
  have inside : (callerCode s).Contains (sitePC s.pc i + BitVec.ofNat 64 j) := by
    unfold sitePC
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]
    exact offset_in entry.callerValid (by change 4 * i.val + j < 152; have := i.isLt; omega)
  exact frame.outside _ (entry.separateStack _ (by simp [code]) _ inside)
    (entry.outputCode _ (by simp [code]) _ inside)

theorem output_grant {s : State} {m : Memory} (entry : Entry s) (frame : MemFrame s m)
    (off width : Nat) (fits : off + width ≤ (output s).size) :
    m.canWrite (destination s + BitVec.ofNat 64 off) width = true := by
  rw [frame.write]
  have grant := entry.outputWrite
  unfold Memory.canWrite at grant ⊢
  change s.mem.allPerm _ (destination s) (output s).size = true at grant
  have split : (output s).size = off + (width + ((output s).size - off - width)) := by omega
  rw [split, Discv5.Zero.ARM64.allPerm_split (p := off)] at grant
  have rest := (Bool.and_eq_true_iff.mp grant).2
  rw [Discv5.Zero.ARM64.allPerm_split (p := width)] at rest
  exact (Bool.and_eq_true_iff.mp rest).1

end Discv5.MsgFinish.ARM64
