import Proofs.Discv5RequestMessageARM64Stack
import Requirements.Discv5RequestMessageARM64

namespace Discv5.RequestMessage.ARM64

open Arm64 Discv5.Baseline
open Discv5.Bucket.ARM64 (offset_in read32_agrees write_bytes_preserves_read)
open Discv5.Copy.ARM64 (writeBytes_outside writeBytes_allPerm)

abbrev Owns := owned

structure MemFrame (initial : State) (current : Memory) : Prop where
  write : ∀ a n, current.canWrite a n = initial.mem.canWrite a n
  read : ∀ a n, initial.mem.canRead a n = true → current.canRead a n = true
  execute : ∀ a n, current.canExec a n = initial.mem.canExec a n
  outside : ∀ a, ¬ Owns initial a → current.cells a = initial.mem.cells a
  perm : current.perm = initial.mem.perm

theorem MemFrame.refl (s : State) : MemFrame s s.mem :=
  ⟨fun _ _ => rfl, fun _ _ h => h, fun _ _ => rfl, fun _ _ => rfl, rfl⟩

theorem MemFrame.writeBytes {s : State} {m : Memory} {address : Address} {bytes : List (BitVec 8)}
    (frame : MemFrame s m) (loan : ∀ i < bytes.length, Owns s (address + BitVec.ofNat 64 i)) :
    MemFrame s (m.writeBytes address bytes) := by
  refine ⟨fun a n => ?_, fun a n => ?_, fun a n => ?_, ?_, ?_⟩
  · unfold Memory.canWrite
    rw [writeBytes_allPerm]
    exact frame.write a n
  · intro grant
    exact write_bytes_preserves_read m address a bytes n (frame.read a n grant)
  · unfold Memory.canExec
    rw [writeBytes_allPerm]
    exact frame.execute a n
  · intro a outside
    rw [writeBytes_outside _ _ _ _ (by
      rintro ⟨i, inBytes, rfl⟩
      exact outside (loan i inBytes))]
    exact frame.outside a outside
  · exact (funext fun p => Discv5.Copy.ARM64.writeBytes_perm m address p bytes).trans frame.perm

theorem code_outside {s : State} (entry : Entry s) {r : Region} (listed : r ∈ code s)
    {a : Address} (inside : r.Contains a) : ¬ Owns s a := by
  have stack := entry.separateStack r (List.mem_append_left _ listed) a inside
  have nested := entry.separateNested r (List.mem_append_left _ listed) a inside
  have output := entry.outputSeparate r (List.mem_append_left _ listed) a inside
  have temp := entry.temporarySeparate r (List.mem_append_left _ listed) a inside
  exact fun h => h.elim stack (fun h => h.elim nested (fun h => h.elim temp output))

def readRegions (s : State) : List Region := [requestLoan s, stateLoan s, sequenceLoan s]

theorem input_outside {s : State} (entry : Entry s) {r : Region} (listed : r ∈ readRegions s)
    {a : Address} (inside : r.Contains a) : ¬ Owns s a := by
  have stack := entry.separateStack r (List.mem_append_right _ (by
    simp only [readRegions, List.mem_cons, List.not_mem_nil, or_false] at listed ⊢; rcases listed with rfl | rfl | rfl <;> simp)) a inside
  have nested := entry.separateNested r (List.mem_append_right _ (by
    simp only [readRegions, List.mem_cons, List.not_mem_nil, or_false] at listed ⊢; rcases listed with rfl | rfl | rfl <;> simp)) a inside
  have output := entry.outputSeparate r (List.mem_append_right _ (by
    simp only [readRegions, List.mem_cons, List.not_mem_nil, or_false] at listed ⊢; rcases listed with rfl | rfl | rfl <;> simp)) a inside
  have temp := entry.temporarySeparate r (List.mem_append_right _ listed) a inside
  exact fun h => h.elim stack (fun h => h.elim nested (fun h => h.elim temp output))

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
    exact offset_in entry.callerValid (by change 4 * i.val + j < 224; have := i.isLt; omega)
  exact frame.outside _ (code_outside entry (by simp [code]) inside)

theorem source_nat {s : State} (entry : Entry s) : (source s).toNat = (scratch s).toNat + 11016 := by
  have bound := entry.scratchValid
  change (scratch s).toNat + 11016 + 37 < 2^64 at bound
  change (scratch s + 11016#64).toNat = _
  rw [BitVec.toNat_add]
  exact Nat.mod_eq_of_lt (by change (scratch s).toNat + 11016 < 2^64; omega)

theorem destination_nat {s : State} (entry : Entry s) : (destination s).toNat = (scratch s).toNat + 5472 := by
  have bound := entry.scratchValid
  change (scratch s).toNat + 11016 + 37 < 2^64 at bound
  change (scratch s + 5472#64).toNat = _
  rw [BitVec.toNat_add]
  exact Nat.mod_eq_of_lt (by change (scratch s).toNat + 5472 < 2^64; omega)

theorem temporary_valid {s : State} (entry : Entry s) : (temporary s).Valid := by
  change (source s).toNat + 37 ≤ 2^64
  rw [source_nat entry]
  exact Nat.le_of_lt entry.scratchValid

theorem output_valid {s : State} (entry : Entry s) : (output s).Valid := by
  change (destination s).toNat + 1304 ≤ 2^64
  rw [destination_nat entry]
  have bound := entry.scratchValid
  change (scratch s).toNat + 11016 + 37 < 2^64 at bound
  omega

theorem temp_grant {s : State} {m : Memory} (entry : Entry s) (frame : MemFrame s m)
    (off width : Nat) (fits : off + width ≤ 37) :
    m.canWrite (source s + BitVec.ofNat 64 off) width = true := by
  rw [frame.write]
  have grant := entry.temporaryWrite
  unfold Memory.canWrite at grant ⊢
  change s.mem.allPerm _ (source s) 37 = true at grant
  have split : 37 = off + (width + (37 - off - width)) := by omega
  rw [split, Discv5.Zero.ARM64.allPerm_split (p := off)] at grant
  have rest := (Bool.and_eq_true_iff.mp grant).2
  rw [Discv5.Zero.ARM64.allPerm_split (p := width)] at rest
  exact (Bool.and_eq_true_iff.mp rest).1

end Discv5.RequestMessage.ARM64
