import Proofs.Discv5NodeAddARM64Readback

namespace Discv5.NodeAdd.ARM64
open Arm64 Discv5.Baseline
open Discv5.Bucket.ARM64 (write64_bytes wordBytes offset_in)
set_option maxRecDepth 10000
set_option maxHeartbeats 1500000

/-- Slot writes leave any byte outside the selected 448-byte slot unchanged. -/
theorem slot_bytes_outside {s : State} {i off : Nat} {m : Memory} {bytes : List (BitVec 8)}
    (entry : Entry s enr) (fit : i < 442) (span : off + bytes.length ≤ 448)
    {p : Address} (outside : ¬(selectedRegion s i).Contains p) :
    (m.writeBytes (slotAddress (view s) i + BitVec.ofNat 64 off) bytes).cells p = m.cells p := by
  apply Discv5.Copy.ARM64.writeBytes_outside
  intro hit
  exact outside (Discv5.EntrySet.ARM64.within_piece (selectedRegion s i) (slot_region entry fit) span hit)

theorem slot_word_outside {s : State} {i off : Nat} {m : Memory}
    (entry : Entry s enr) (fit : i < 442) (span : off + 8 ≤ 448) (word : Address)
    {p : Address} (outside : ¬(selectedRegion s i).Contains p) :
    (m.write64 (slotAddress (view s) i + BitVec.ofNat 64 off) word).cells p = m.cells p := by
  rw [write64_bytes]
  apply slot_bytes_outside entry fit _ outside
  simpa [wordBytes] using span

theorem writeRecord_outside {s : State} {i : Nat} {m : Memory}
    (entry : Entry s enr) (fit : i < 442) {p : Address} (outside : ¬(selectedRegion s i).Contains p) :
    (writeRecord s enr i m).cells p = m.cells p := by
  unfold writeRecord
  rw [slot_bytes_outside (off:=144) entry fit (by simp only [Discv5.Copy.ARM64.readBytes_length]; have h := entry.recordBound.2; omega) outside]
  rw [slot_word_outside (off:=136) entry fit (by decide) _ outside]
  rw [slot_word_outside (off:=112) entry fit (by decide) _ outside]
  rw [slot_bytes_outside (off:=72) entry fit (by simp [Discv5.Copy.ARM64.readBytes_length]) outside]
  rw [slot_bytes_outside (off:=32) entry fit (by simp [Discv5.Copy.ARM64.readBytes_length]) outside]
  simpa using (slot_bytes_outside (off:=0) entry fit (m:=m)
    (bytes:=Discv5.Copy.ARM64.readBytes m (enrBase s) 32) (by simp [Discv5.Copy.ARM64.readBytes_length]) outside)

theorem install_before_schedule_outside {s : State} {i : Nat} {m : Memory} (entry : Entry s enr)
    (fit : i < 442) {p : Address} (outside : ¬(selectedRegion s i).Contains p) :
    (stampSlot s i (tagSlot s i (selectedBucket s enr)
      (Discv5.Zero.ARM64.fill m (slotAddress (view s) i) 448))).cells p = m.cells p := by
  unfold stampSlot tagSlot
  rw [slot_word_outside (off:=128) entry fit (by decide) _ outside]
  rw [slot_word_outside (off:=120) entry fit (by decide) _ outside]
  change (((Discv5.Zero.ARM64.fill m (slotAddress (view s) i) 448).writeBytes
    (slotAddress (view s) i+104#64) [_]).writeBytes (slotAddress (view s) i+105#64) [_]).cells p = _
  rw [slot_bytes_outside (off:=105) entry fit (by simp) outside]
  rw [slot_bytes_outside (off:=104) entry fit (by simp) outside]
  change (m.writeBytes (slotAddress (view s) i) (List.replicate 448 0)).cells p = m.cells p
  simpa using (slot_bytes_outside (off:=0) entry fit (m:=m) (bytes:=List.replicate 448 0) (by simp) outside)

/-- Exact native first-refresh timer, including the unchanged nonzero case. -/
theorem completed_install_timer {s t : State} {events : List Event} {i : Nat}
    {marker bucket : BitVec 8} {ep : Discv5.ENREndpoint.Endpoint}
    (entry : Entry s enr) (children : CheckedChildren) (complete : Completed s t events)
    (decision : reference (view s) (decodedRecord s enr) = .install i marker bucket ep) :
    t.mem.read64 (stateBase s+168#64) =
      if (view s).nextRefresh = 0#64 then now s+1000#64 else (view s).nextRefresh := by
  have materialized := ((complete_and_progress entry children).1 t events complete).effects
  rw [decision] at materialized
  obtain ⟨fit,prepared,frame,_,stored,_⟩ := materialized
  rw [decision] at stored
  change t.mem = writeRecord s enr i (refreshedSchedule s (stampSlot s i
    (tagSlot s i (selectedBucket s enr) (Discv5.Zero.ARM64.fill prepared (slotAddress (view s) i) 448)))) at stored
  let installed := stampSlot s i (tagSlot s i (selectedBucket s enr)
    (Discv5.Zero.ARM64.fill prepared (slotAddress (view s) i) 448))
  have timer (j : Nat) (hj : j < 8) : (refreshLoan s).Contains (stateBase s+168#64+BitVec.ofNat 64 j) :=
    offset_in (entry.writeValid (refreshLoan s) (by simp [writeRegions])) hj
  have slotAway (j : Nat) (hj : j < 8) : ¬(selectedRegion s i).Contains (stateBase s+168#64+BitVec.ofNat 64 j) :=
    refresh_apart entry fit _ (timer j hj)
  have unchanged : installed.read64 (stateBase s+168#64) = (view s).nextRefresh := by
    change installed.read64 (stateBase s+168#64) = s.mem.read64 (stateBase s+168#64)
    apply Discv5.ENREndpoint.ARM64.read64_same
    intro j hj
    rw [install_before_schedule_outside entry fit (slotAway j hj)]
    apply frame.outside
    intro overlap
    exact entry.stackSeparate (stateHeader s) (by simp [readRegions]) (prefix_not_stack s) _ overlap
      (refresh_in_header entry (timer j hj))
  rw [stored]
  have copyTimer : (writeRecord s enr i (refreshedSchedule s installed)).read64 (stateBase s+168#64) =
      (refreshedSchedule s installed).read64 (stateBase s+168#64) := by
    apply Discv5.ENREndpoint.ARM64.read64_same
    intro j hj
    exact writeRecord_outside entry fit (slotAway j hj)
  rw [copyTimer]
  unfold refreshedSchedule
  split
  · exact Discv5.Bucket.ARM64.read64_write64 _ _ _
  · exact unchanged


theorem refresh_table_apart {s : State} (entry : Entry s enr) :
    (refreshLoan s).Disjoint (tableLoan s) := by
  intro a timer table
  have early := (refresh_in_header entry timer).2
  have late := table.1
  have span := entry.tableExtent
  change a.toNat < (stateBase s).toNat+2096 at early
  change (stateBase s+2096#64).toNat ≤ a.toNat at late
  rw [BitVec.toNat_add,show (2096#64).toNat=2096 from rfl,Nat.mod_eq_of_lt (by omega)] at late
  omega

theorem completed_selected_table_frame {s t : State} {events : List Event} {i : Nat}
    (entry : Entry s enr) (children : CheckedChildren) (complete : Completed s t events)
    (decision : (∃ ep, reference (view s) (decodedRecord s enr) = .refresh i ep) ∨
      ∃ marker bucket ep, reference (view s) (decodedRecord s enr) = .install i marker bucket ep) :
    ∀ a, (tableLoan s).Contains a → ¬(selectedRegion s i).Contains a → t.mem.cells a = s.mem.cells a := by
  have materialized := ((complete_and_progress entry children).1 t events complete).effects
  rcases decision with ⟨ep,eq⟩ | ⟨marker,bucket,ep,eq⟩ <;> rw [eq] at materialized
  all_goals
    obtain ⟨_,_,_,_,_,frame⟩ := materialized
    intro a table outside
    apply frame.outside a _ outside _
    · intro stack
      exact entry.stackSeparate (tableLoan s) (by simp [readRegions]) (table_not_stack s) a stack table
    · intro timer
      exact refresh_table_apart entry a timer table

theorem completed_refresh_timer {s t : State} {events : List Event} {i : Nat}
    {ep : Discv5.ENREndpoint.Endpoint} (entry : Entry s enr) (children : CheckedChildren)
    (complete : Completed s t events)
    (decision : reference (view s) (decodedRecord s enr) = .refresh i ep) :
    t.mem.read64 (stateBase s+168#64) = (view s).nextRefresh := by
  have materialized := ((complete_and_progress entry children).1 t events complete).effects
  rw [decision] at materialized
  obtain ⟨fit,prepared,frame,_,stored,_⟩ := materialized
  rw [decision] at stored
  change t.mem = writeRecord s enr i prepared at stored
  rw [stored]
  change (writeRecord s enr i prepared).read64 (stateBase s+168#64) = s.mem.read64 (stateBase s+168#64)
  apply Discv5.ENREndpoint.ARM64.read64_same
  intro j hj
  have timer : (refreshLoan s).Contains (stateBase s+168#64+BitVec.ofNat 64 j) :=
    offset_in (entry.writeValid (refreshLoan s) (by simp [writeRegions])) hj
  rw [writeRecord_outside entry fit (refresh_apart entry fit _ timer)]
  apply frame.outside
  intro stack
  exact entry.stackSeparate (stateHeader s) (by simp [readRegions]) (prefix_not_stack s) _ stack
    (refresh_in_header entry timer)

end Discv5.NodeAdd.ARM64
