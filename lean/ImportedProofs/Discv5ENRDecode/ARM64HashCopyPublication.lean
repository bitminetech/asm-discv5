import ImportedProofs.Discv5ENRDecode.ARM64CopyReplay
import ImportedProofs.Discv5HashARM64.CopyAuthority

namespace Discv5.ENRDecode.ARM64

open Arm64
open Discv5.Copy.ARM64 (Observation Completed wholeCall kept_status wordTrace byteTrace callTrace wordSites
  byteSites storeWord storeByte)
open Discv5.Hash.ARM64 (RawCopyEntry copyState copy_entry count stackPayloadAddress)

private theorem wordsWrite (base dst src : BitVec 64) (n k : Nat) (inside : k < 8 * n) :
    ∃ event ∈ wordTrace base dst src n,
      dst + BitVec.ofNat 64 k ∈ (copyObservationAccesses event).writes := by
  induction n generalizing dst src k with
  | zero => omega
  | succ n ih =>
      by_cases first : k < 8
      · let event : Observation := ⟨base + 12, storeWord, none, some (dst, 8)⟩
        refine ⟨event, ?_, ?_⟩
        · unfold wordTrace
          exact List.mem_append_left _ (by simp [event, wordSites])
        · exact List.mem_map_of_mem (List.mem_range.mpr first)
      · obtain ⟨event, present, stored⟩ := ih (dst + 8) (src + 8) (k - 8) (by omega)
        refine ⟨event, List.mem_append_right _ present, ?_⟩
        have address : dst + BitVec.ofNat 64 k = (dst + 8#64) + BitVec.ofNat 64 (k - 8) := by
          rw [BitVec.add_assoc, ← BitVec.ofNat_add]
          congr 2
          omega
        exact address ▸ stored

private theorem bytesWrite (base dst src : BitVec 64) (n k : Nat) (inside : k < n) :
    ∃ event ∈ byteTrace base dst src n,
      dst + BitVec.ofNat 64 k ∈ (copyObservationAccesses event).writes := by
  induction n generalizing dst src k with
  | zero => omega
  | succ n ih =>
      cases k with
      | zero =>
          let event : Observation := ⟨base + 32, storeByte, none, some (dst, 1)⟩
          refine ⟨event, ?_, ?_⟩
          · unfold byteTrace
            exact List.mem_append_left _ (by simp [event, byteSites])
          · exact List.mem_map_of_mem (List.mem_range.mpr (by decide))
      | succ k =>
          obtain ⟨event, present, stored⟩ := ih (dst + 1) (src + 1) k (by omega)
          refine ⟨event, List.mem_append_right _ present, ?_⟩
          have address : dst + BitVec.ofNat 64 (k + 1) = (dst + 1#64) + BitVec.ofNat 64 k := by
            rw [BitVec.add_assoc, ← BitVec.ofNat_add, Nat.add_comm 1]
          exact address ▸ stored

private theorem callWrites (base dst src : BitVec 64) (n k : Nat) (inside : k < n) :
    ∃ event ∈ callTrace base dst src n,
      dst + BitVec.ofNat 64 k ∈ (copyObservationAccesses event).writes := by
  unfold callTrace
  by_cases word : k < 8 * (n / 8)
  · obtain ⟨event, present, stored⟩ := wordsWrite base dst src (n / 8) k word
    exact ⟨event, List.mem_append_left _ present, stored⟩
  · obtain ⟨event, present, stored⟩ := bytesWrite base (dst + BitVec.ofNat 64 (8 * (n / 8)))
      (src + BitVec.ofNat 64 (8 * (n / 8))) (n % 8) (k - 8 * (n / 8)) (by omega)
    refine ⟨event, List.mem_append_right _ present, ?_⟩
    have address : dst + BitVec.ofNat 64 k =
        dst + BitVec.ofNat 64 (8 * (n / 8)) + BitVec.ofNat 64 (k - 8 * (n / 8)) := by
      rw [BitVec.add_assoc, ← BitVec.ofNat_add]
      congr 2
      omega
    exact address ▸ stored

theorem hashCopyPublishes {base target : BitVec 64} {calls : Discv5.Hash.ARM64.CallWords} {s out : State}
    {events : List Observation} (entry : RawCopyEntry base target calls s)
    (done : Completed (copyState s target) out events)
    (k : Nat) (inside : k < count s) :
    ∃ event ∈ events, stackPayloadAddress s + BitVec.ofNat 64 k ∈ (copyObservationAccesses event).writes := by
  let child := copyState s target
  have permit := copy_entry entry
  obtain ⟨expected, replay, returned, kept, _, _⟩ := wholeCall permit.cursor rfl
  have completed : Completed child expected _ :=
    ⟨replay, returned, (kept_status kept).trans permit.cursor.live.running⟩
  obtain ⟨_, _, _, _, _, _, unique, _⟩ := _root_.ARM64.discv5_copy.equal.termination child permit
  have observed := (unique _ _ done).2.trans (unique _ _ completed).2.symm
  rw [observed]
  exact callWrites target (stackPayloadAddress s) (s.readReg64 .x0) (count s) k inside

end Discv5.ENRDecode.ARM64
