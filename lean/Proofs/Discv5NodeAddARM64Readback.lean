import Models.Discv5NodeAddARM64Contract
import Proofs.Discv5NodeAddARM64Unique
import Proofs.Discv5CopyARM64Memory

namespace Discv5.NodeAdd.ARM64
open Arm64 Discv5.Baseline

/-- Memory immediately before the native copy of the raw ENR into a slot. -/
def beforeRecordBytes (s : State) (enr : EthLib.Networking.Enr.Enr) (i : Nat) (m : Memory) : Memory :=
  let a := slotAddress (view s) i
  let withId := m.writeBytes a (Discv5.Copy.ARM64.readBytes m (enrBase s) 32)
  let withKey := withId.writeBytes (a+32#64) (Discv5.Copy.ARM64.readBytes withId (enrBase s+32#64) 33)
  let withEndpoint := withKey.writeBytes (a+72#64) (Discv5.Copy.ARM64.readBytes withKey (endpointBase s) 32)
  let withSequence := withEndpoint.write64 (a+112#64) (incomingSequence enr)
  withSequence.write64 (a+136#64) (recordLengthWord s)

/-- Reading the native record field after the copy yields exactly the bytes
that the last linked copy read. The separate loan proof must identify those
bytes with the call-entry record. -/
theorem writeRecord_bytes (s : State) (enr : EthLib.Networking.Enr.Enr) (i : Nat) (m : Memory)
    (bound : recordLength s ≤ 300) :
    Discv5.Copy.ARM64.readBytes (writeRecord s enr i m)
      (slotAddress (view s) i+144#64) (recordLength s) =
    Discv5.Copy.ARM64.readBytes (beforeRecordBytes s enr i m) (payloadBase s) (recordLength s) := by
  let before := beforeRecordBytes s enr i m
  let bytes := Discv5.Copy.ARM64.readBytes before (payloadBase s) (recordLength s)
  have len : bytes.length = recordLength s := Discv5.Copy.ARM64.readBytes_length _ _ _
  have width : bytes.length ≤ 2^64 := by rw [len]; omega
  have copied := Discv5.Copy.ARM64.read_written before (slotAddress (view s) i+144#64) bytes width
  rw [len] at copied
  exact copied

end Discv5.NodeAdd.ARM64

namespace Discv5.NodeAdd.ARM64
open Arm64 Discv5.Baseline
open Discv5.Bucket.ARM64 (offset_in)

/-- All writes preceding the raw-record copy stay within the selected slot. -/
theorem beforeRecordBytes_frame {s : State} {m : Memory} {i : Nat}
    (entry : Entry s enr) (fit : i<442) (frame : CommitFrame s i m) :
    CommitFrame s i (beforeRecordBytes s enr i m) := by
  let a := slotAddress (view s) i
  let b := m.writeBytes a (Discv5.Copy.ARM64.readBytes m (enrBase s) 32)
  let c := b.writeBytes (a+32#64) (Discv5.Copy.ARM64.readBytes b (enrBase s+32#64) 33)
  let d := c.writeBytes (a+72#64) (Discv5.Copy.ARM64.readBytes c (endpointBase s) 32)
  let e := d.write64 (a+112#64) (incomingSequence enr)
  have bFrame : CommitFrame s i b := by
    have h := frame.write (selectedRegion s i) (slot_region entry fit) (.inl rfl) (off:=0)
      (Discv5.Copy.ARM64.readBytes m (enrBase s) 32)
      (by rw [Discv5.Copy.ARM64.readBytes_length]; change _ ≤ 448; decide)
    simpa [b,a,selectedRegion] using h
  have cFrame : CommitFrame s i c := by
    have h := bFrame.write (selectedRegion s i) (slot_region entry fit) (.inl rfl) (off:=32)
      (Discv5.Copy.ARM64.readBytes b (enrBase s+32#64) 33)
      (by rw [Discv5.Copy.ARM64.readBytes_length]; change _ ≤ 448; decide)
    simpa [c,a,selectedRegion] using h
  have dFrame : CommitFrame s i d := by
    have h := cFrame.write (selectedRegion s i) (slot_region entry fit) (.inl rfl) (off:=72)
      (Discv5.Copy.ARM64.readBytes c (endpointBase s) 32)
      (by rw [Discv5.Copy.ARM64.readBytes_length]; change _ ≤ 448; decide)
    simpa [d,a,selectedRegion] using h
  have eFrame : CommitFrame s i e := by
    simpa [e,a] using dFrame.nodeWord (off:=112) entry fit (by decide) (incomingSequence enr)
  have final := eFrame.nodeWord (off:=136) entry fit (by decide) (recordLengthWord s)
  simpa [beforeRecordBytes,e,d,c,b,a] using final

end Discv5.NodeAdd.ARM64

namespace Discv5.NodeAdd.ARM64
open Arm64 Discv5.Baseline
open Discv5.Bucket.ARM64 (offset_in)

theorem copied_bytes_agree {m n : Memory} {base : Address} {len : Nat}
    (same : ∀ a, Discv5.Copy.ARM64.Within base len a → m.cells a = n.cells a) :
    Discv5.Copy.ARM64.readBytes m base len = Discv5.Copy.ARM64.readBytes n base len := by
  induction len generalizing base with
  | zero => rfl
  | succ len ih =>
    have first : m.read8 base = n.read8 base := by
      unfold Memory.read8
      rw [same base ⟨0,by omega,by simp⟩]
    have rest : ∀ a, Discv5.Copy.ARM64.Within (base+1#64) len a → m.cells a=n.cells a := by
      intro a hit
      apply same
      simpa only [Nat.add_comm 1 len] using Discv5.Zero.ARM64.Within.suffix (m:=1) hit
    change m.read8 base :: Discv5.Copy.ARM64.readBytes m (base+1#64) len =
      n.read8 base :: Discv5.Copy.ARM64.readBytes n (base+1#64) len
    rw [first,ih rest]

/-- The copied ENR payload comes from the original read-only input, despite
all earlier writes to the selected table slot. -/
theorem writeRecord_original_bytes {s : State} {m : Memory} {i : Nat}
    (entry : Entry s enr) (fit : i<442) (frame : CommitFrame s i m) :
    Discv5.Copy.ARM64.readBytes (writeRecord s enr i m)
      (slotAddress (view s) i+144#64) (recordLength s) =
    Discv5.Copy.ARM64.readBytes s.mem (payloadBase s) (recordLength s) := by
  rw [writeRecord_bytes _ _ _ _ entry.recordBound.2]
  apply copied_bytes_agree
  intro a inside
  have before := beforeRecordBytes_frame entry fit frame
  apply before.protect entry fit (List.mem_append_left _ (show recordPayload s ∈ readRegions s by simp [readRegions]))
    (payload_not_stack entry) (by simp)
  change (recordPayload s).Contains a
  obtain ⟨j,bound,rfl⟩ := inside
  exact offset_in (entry.readValid (recordPayload s) (by simp [readRegions])) bound

end Discv5.NodeAdd.ARM64

namespace Discv5.NodeAdd.ARM64
open Arm64 Discv5.Baseline

/-- A completed refresh stores the original encoded ENR bytes in its slot. -/
theorem completed_refresh_original_bytes {s t : State} {events : List Event} {i : Nat}
    {endpoint : Discv5.ENREndpoint.Endpoint}
    (entry : Entry s enr) (children : CheckedChildren) (complete : Completed s t events)
    (decision : reference (view s) (decodedRecord s enr) = .refresh i endpoint) :
    Discv5.Copy.ARM64.readBytes t.mem (slotAddress (view s) i+144#64) (recordLength s) =
      Discv5.Copy.ARM64.readBytes s.mem (payloadBase s) (recordLength s) := by
  have executed := (complete_and_progress entry children).1 t events complete
  have materialized := executed.effects
  rw [decision] at materialized
  obtain ⟨fit,prepared,frame,_,stored,_⟩ := materialized
  rw [decision] at stored
  change t.mem = writeRecord s enr i prepared at stored
  rw [stored]
  exact writeRecord_original_bytes entry fit frame.commit

end Discv5.NodeAdd.ARM64

namespace Discv5.NodeAdd.ARM64
open Arm64 Discv5.Baseline

/-- Zeroing and initializing a selected slot preserves the permitted frame. -/
theorem installMemory_frame {s : State} {m : Memory} {i : Nat} {bucket : Address}
    (entry : Entry s enr) (fit : i<442) (frame : StackFrame s m) :
    CommitFrame s i (refreshedSchedule s (stampSlot s i (tagSlot s i bucket
      (Discv5.Zero.ARM64.fill m (slotAddress (view s) i) 448)))) := by
  let a := slotAddress (view s) i
  let z := Discv5.Zero.ARM64.fill m a 448
  let b := z.write8 (a+104#64) (chosenKind s bucket)
  let c := b.write8 (a+105#64) (bucket.truncate 8)
  let d := c.write64 (a+120#64) (now s)
  let e := d.write64 (a+128#64) (now s)
  have zFrame : CommitFrame s i z := by
    have h := frame.commit.write (selectedRegion s i) (slot_region entry fit) (.inl rfl) (off:=0)
      (List.replicate 448 0) (by rw [List.length_replicate]; change 0+448≤448; decide)
    change CommitFrame s i (m.writeBytes (a+0#64) (List.replicate 448 0)) at h
    rw [BitVec.add_zero] at h
    exact h
  have bFrame : CommitFrame s i b := by
    simpa [b,a] using zFrame.nodeByte (off:=104) entry fit (by decide) (chosenKind s bucket)
  have cFrame : CommitFrame s i c := by
    simpa [c,a] using bFrame.nodeByte (off:=105) entry fit (by decide) (bucket.truncate 8)
  have dFrame : CommitFrame s i d := by
    simpa [d,a] using cFrame.nodeWord (off:=120) entry fit (by decide) (now s)
  have eFrame : CommitFrame s i e := by
    simpa [e,a] using dFrame.nodeWord (off:=128) entry fit (by decide) (now s)
  change CommitFrame s i (refreshedSchedule s e)
  unfold refreshedSchedule
  split
  · exact eFrame.refreshWord entry _
  · exact eFrame

theorem completed_install_original_bytes {s t : State} {events : List Event} {i : Nat}
    {marker bucket : BitVec 8} {endpoint : Discv5.ENREndpoint.Endpoint}
    (entry : Entry s enr) (children : CheckedChildren) (complete : Completed s t events)
    (decision : reference (view s) (decodedRecord s enr) = .install i marker bucket endpoint) :
    Discv5.Copy.ARM64.readBytes t.mem (slotAddress (view s) i+144#64) (recordLength s) =
      Discv5.Copy.ARM64.readBytes s.mem (payloadBase s) (recordLength s) := by
  have executed := (complete_and_progress entry children).1 t events complete
  have materialized := executed.effects
  rw [decision] at materialized
  obtain ⟨fit,prepared,frame,_,stored,_⟩ := materialized
  rw [decision] at stored
  change t.mem = writeRecord s enr i (refreshedSchedule s (stampSlot s i
    (tagSlot s i (selectedBucket s enr) (Discv5.Zero.ARM64.fill prepared (slotAddress (view s) i) 448)))) at stored
  rw [stored]
  exact writeRecord_original_bytes entry fit (installMemory_frame entry fit frame)

end Discv5.NodeAdd.ARM64

namespace Discv5.NodeAdd.ARM64
open Arm64 Discv5.Baseline

/-- Distinct bounded subranges of a slot do not alias even under 64-bit
address arithmetic. -/
theorem slot_pieces_apart (base : Address) (a alen b blen : Nat)
    (boundsA : a+alen≤448) (boundsB : b+blen≤448)
    (separate : a+alen≤b ∨ b+blen≤a) :
    ∀ p, Discv5.Copy.ARM64.Within (base+BitVec.ofNat 64 a) alen p →
      ¬ Discv5.Copy.ARM64.Within (base+BitVec.ofNat 64 b) blen p := by
  intro p ⟨i,hi,pi⟩ ⟨j,hj,pj⟩
  have eq : BitVec.ofNat 64 (a+i) = BitVec.ofNat 64 (b+j) := by
    apply (BitVec.add_right_inj base).mp
    simpa only [BitVec.ofNat_add,BitVec.add_assoc] using pi.symm.trans pj
  have natural := congrArg BitVec.toNat eq
  rw [BitVec.toNat_ofNat,BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt (by omega : a+i<2^64),Nat.mod_eq_of_lt (by omega : b+j<2^64)] at natural
  omega

end Discv5.NodeAdd.ARM64

namespace Discv5.NodeAdd.ARM64
open Arm64 Discv5.Baseline
open Discv5.Bucket.ARM64 (write64_bytes wordBytes)

theorem slot_read_after_bytes (m : Memory) (base : Address) (a alen b : Nat)
    (bytes : List (BitVec 8)) (boundsA : a+alen≤448) (boundsB : b+bytes.length≤448)
    (apart : a+alen≤b ∨ b+bytes.length≤a) :
    Discv5.Copy.ARM64.readBytes (m.writeBytes (base+BitVec.ofNat 64 b) bytes)
      (base+BitVec.ofNat 64 a) alen = Discv5.Copy.ARM64.readBytes m (base+BitVec.ofNat 64 a) alen :=
  Discv5.Copy.ARM64.readBytes_outside _ _ _ _ _ (slot_pieces_apart base a alen b bytes.length boundsA boundsB apart)

theorem slot_read_after_word (m : Memory) (base : Address) (a alen b : Nat) (word : Address)
    (boundsA : a+alen≤448) (boundsB : b+8≤448) (apart : a+alen≤b ∨ b+8≤a) :
    Discv5.Copy.ARM64.readBytes (m.write64 (base+BitVec.ofNat 64 b) word)
      (base+BitVec.ofNat 64 a) alen = Discv5.Copy.ARM64.readBytes m (base+BitVec.ofNat 64 a) alen := by
  rw [write64_bytes]
  apply slot_read_after_bytes
  · exact boundsA
  · simpa [wordBytes] using boundsB
  · simpa [wordBytes] using apart

/-- The native sequence of endpoint and record writes leaves the copied
compressed-key field intact. -/
theorem writeRecord_key_readback (s : State) (enr : EthLib.Networking.Enr.Enr) (i : Nat) (m : Memory)
    (bound : recordLength s ≤ 300) :
    let a := slotAddress (view s) i
    let b := m.writeBytes a (Discv5.Copy.ARM64.readBytes m (enrBase s) 32)
    Discv5.Copy.ARM64.readBytes (writeRecord s enr i m) (a+32#64) 33 =
      Discv5.Copy.ARM64.readBytes b (enrBase s+32#64) 33 := by
  let a := slotAddress (view s) i
  let b := m.writeBytes a (Discv5.Copy.ARM64.readBytes m (enrBase s) 32)
  let bytes := Discv5.Copy.ARM64.readBytes b (enrBase s+32#64) 33
  let c := b.writeBytes (a+32#64) bytes
  let endpoint := Discv5.Copy.ARM64.readBytes c (endpointBase s) 32
  let d := c.writeBytes (a+72#64) endpoint
  let e := d.write64 (a+112#64) (incomingSequence enr)
  let f := e.write64 (a+136#64) (recordLengthWord s)
  let payload := Discv5.Copy.ARM64.readBytes f (payloadBase s) (recordLength s)
  have payloadLen : payload.length = recordLength s := Discv5.Copy.ARM64.readBytes_length _ _ _
  have endpointLen : endpoint.length = 32 := Discv5.Copy.ARM64.readBytes_length _ _ _
  have bytesLen : bytes.length = 33 := Discv5.Copy.ARM64.readBytes_length _ _ _
  change Discv5.Copy.ARM64.readBytes (f.writeBytes (a+144#64) payload) (a+32#64) 33 = bytes
  have first := slot_read_after_bytes f a 32 33 144 payload (by decide)
    (by rw [payloadLen]; omega) (by left; decide)
  rw [first]
  have second := slot_read_after_word e a 32 33 136 (recordLengthWord s) (by decide) (by decide) (by left; decide)
  change Discv5.Copy.ARM64.readBytes (e.write64 (a+136#64) (recordLengthWord s)) (a+32#64) 33 = bytes
  rw [second]
  have third := slot_read_after_word d a 32 33 112 (incomingSequence enr) (by decide) (by decide) (by left; decide)
  change Discv5.Copy.ARM64.readBytes (d.write64 (a+112#64) (incomingSequence enr)) (a+32#64) 33 = bytes
  rw [third]
  have fourth := slot_read_after_bytes c a 32 33 72 endpoint (by decide)
    (by rw [endpointLen]; decide) (by left; decide)
  change Discv5.Copy.ARM64.readBytes (c.writeBytes (a+72#64) endpoint) (a+32#64) 33 = bytes
  rw [fourth]
  change Discv5.Copy.ARM64.readBytes (b.writeBytes (a+32#64) bytes) (a+32#64) 33 = bytes
  have h := Discv5.Copy.ARM64.read_written b (a+32#64) bytes (by rw [bytesLen]; decide)
  rwa [bytesLen] at h

end Discv5.NodeAdd.ARM64

namespace Discv5.NodeAdd.ARM64
open Arm64 Discv5.Baseline
open Discv5.EntrySet.ARM64 (within_piece)

theorem writeRecord_original_key {s : State} {m : Memory} {i : Nat}
    (entry : Entry s enr) (fit : i<442) (frame : CommitFrame s i m) :
    Discv5.Copy.ARM64.readBytes (writeRecord s enr i m) (slotAddress (view s) i+32#64) 33 =
      Discv5.Copy.ARM64.readBytes s.mem (enrBase s+32#64) 33 := by
  rw [writeRecord_key_readback _ _ _ _ entry.recordBound.2]
  let b := m.writeBytes (slotAddress (view s) i) (Discv5.Copy.ARM64.readBytes m (enrBase s) 32)
  have bFrame : CommitFrame s i b := by
    have h := frame.write (selectedRegion s i) (slot_region entry fit) (.inl rfl) (off:=0)
      (Discv5.Copy.ARM64.readBytes m (enrBase s) 32)
      (by rw [Discv5.Copy.ARM64.readBytes_length]; change 0+32≤448; decide)
    simpa [b,selectedRegion] using h
  apply copied_bytes_agree
  intro a inside
  apply bFrame.protect entry fit (List.mem_append_left _ (show enrInput s ∈ readRegions s by simp [readRegions]))
    (enr_not_stack s) (by simp)
  obtain ⟨j,bound,rfl⟩ := inside
  change (enrInput s).Contains ((enrBase s+32#64)+BitVec.ofNat 64 j)
  rw [BitVec.add_assoc,show 32#64 = BitVec.ofNat 64 32 from rfl,← BitVec.ofNat_add]
  exact Discv5.Bucket.ARM64.offset_in (entry.readValid (enrInput s) (by simp [readRegions])) (by
    change 32+j<128
    omega)

end Discv5.NodeAdd.ARM64

namespace Discv5.NodeAdd.ARM64
open Arm64 Discv5.Baseline

theorem completed_refresh_original_key {s t : State} {events : List Event} {i : Nat}
    {endpoint : Discv5.ENREndpoint.Endpoint}
    (entry : Entry s enr) (children : CheckedChildren) (complete : Completed s t events)
    (decision : reference (view s) (decodedRecord s enr) = .refresh i endpoint) :
    Discv5.Copy.ARM64.readBytes t.mem (slotAddress (view s) i+32#64) 33 =
      Discv5.Copy.ARM64.readBytes s.mem (enrBase s+32#64) 33 := by
  have materialized := ((complete_and_progress entry children).1 t events complete).effects
  rw [decision] at materialized
  obtain ⟨fit,prepared,frame,_,stored,_⟩ := materialized
  rw [decision] at stored
  change t.mem = writeRecord s enr i prepared at stored
  rw [stored]
  exact writeRecord_original_key entry fit frame.commit

theorem completed_install_original_key {s t : State} {events : List Event} {i : Nat}
    {marker bucket : BitVec 8} {endpoint : Discv5.ENREndpoint.Endpoint}
    (entry : Entry s enr) (children : CheckedChildren) (complete : Completed s t events)
    (decision : reference (view s) (decodedRecord s enr) = .install i marker bucket endpoint) :
    Discv5.Copy.ARM64.readBytes t.mem (slotAddress (view s) i+32#64) 33 =
      Discv5.Copy.ARM64.readBytes s.mem (enrBase s+32#64) 33 := by
  have materialized := ((complete_and_progress entry children).1 t events complete).effects
  rw [decision] at materialized
  obtain ⟨fit,prepared,frame,_,stored,_⟩ := materialized
  rw [decision] at stored
  change t.mem = writeRecord s enr i (refreshedSchedule s (stampSlot s i
    (tagSlot s i (selectedBucket s enr) (Discv5.Zero.ARM64.fill prepared (slotAddress (view s) i) 448)))) at stored
  rw [stored]
  exact writeRecord_original_key entry fit (installMemory_frame entry fit frame)

end Discv5.NodeAdd.ARM64

namespace Discv5.NodeAdd.ARM64
open Arm64 Discv5.Baseline

set_option maxRecDepth 10000
set_option maxHeartbeats 3000000

theorem writeRecord_id_readback (s : State) (enr : EthLib.Networking.Enr.Enr) (i : Nat) (m : Memory)
    (bound : recordLength s ≤ 300) :
    Discv5.Copy.ARM64.readBytes (writeRecord s enr i m) (slotAddress (view s) i) 32 =
      Discv5.Copy.ARM64.readBytes m (enrBase s) 32 := by
  let a := slotAddress (view s) i
  let id := Discv5.Copy.ARM64.readBytes m (enrBase s) 32
  let b := m.writeBytes a id
  let key := Discv5.Copy.ARM64.readBytes b (enrBase s+32#64) 33
  let c := b.writeBytes (a+32#64) key
  let endpoint := Discv5.Copy.ARM64.readBytes c (endpointBase s) 32
  let d := c.writeBytes (a+72#64) endpoint
  let e := d.write64 (a+112#64) (incomingSequence enr)
  let f := e.write64 (a+136#64) (recordLengthWord s)
  let payload := Discv5.Copy.ARM64.readBytes f (payloadBase s) (recordLength s)
  have payloadLen : payload.length = recordLength s := Discv5.Copy.ARM64.readBytes_length _ _ _
  have endpointLen : endpoint.length = 32 := Discv5.Copy.ARM64.readBytes_length _ _ _
  have keyLen : key.length = 33 := Discv5.Copy.ARM64.readBytes_length _ _ _
  have idLen : id.length = 32 := Discv5.Copy.ARM64.readBytes_length _ _ _
  rw [show slotAddress (view s) i = a+0#64 by simp [a]]
  change Discv5.Copy.ARM64.readBytes (f.writeBytes (a+144#64) payload) (a+0#64) 32 = id
  rw [slot_read_after_bytes f a 0 32 144 payload (by decide) (by rw [payloadLen]; omega) (by left; decide)]
  change Discv5.Copy.ARM64.readBytes (e.write64 (a+136#64) (recordLengthWord s)) (a+0#64) 32 = id
  rw [slot_read_after_word e a 0 32 136 (recordLengthWord s) (by decide) (by decide) (by left; decide)]
  change Discv5.Copy.ARM64.readBytes (d.write64 (a+112#64) (incomingSequence enr)) (a+0#64) 32 = id
  rw [slot_read_after_word d a 0 32 112 (incomingSequence enr) (by decide) (by decide) (by left; decide)]
  change Discv5.Copy.ARM64.readBytes (c.writeBytes (a+72#64) endpoint) (a+0#64) 32 = id
  rw [slot_read_after_bytes c a 0 32 72 endpoint (by decide) (by rw [endpointLen]; decide) (by left; decide)]
  change Discv5.Copy.ARM64.readBytes (b.writeBytes (a+32#64) key) (a+0#64) 32 = id
  rw [slot_read_after_bytes b a 0 32 32 key (by decide) (by rw [keyLen]; decide) (by left; decide)]
  rw [BitVec.add_zero]
  change Discv5.Copy.ARM64.readBytes (m.writeBytes a id) a 32 = id
  have h := Discv5.Copy.ARM64.read_written m a id (by rw [idLen]; decide)
  rwa [idLen] at h

theorem writeRecord_original_id {s : State} {m : Memory} {i : Nat}
    (entry : Entry s enr) (fit : i<442) (frame : CommitFrame s i m) :
    Discv5.Copy.ARM64.readBytes (writeRecord s enr i m) (slotAddress (view s) i) 32 =
      Discv5.Copy.ARM64.readBytes s.mem (enrBase s) 32 := by
  rw [writeRecord_id_readback _ _ _ _ entry.recordBound.2]
  apply copied_bytes_agree
  intro a inside
  apply frame.protect entry fit (List.mem_append_left _ (show enrInput s ∈ readRegions s by simp [readRegions]))
    (enr_not_stack s) (by simp)
  obtain ⟨j,bound,rfl⟩ := inside
  exact Discv5.Bucket.ARM64.offset_in (entry.readValid (enrInput s) (by simp [readRegions])) (by
    change j<128
    omega)

end Discv5.NodeAdd.ARM64

namespace Discv5.NodeAdd.ARM64
open Arm64 Discv5.Baseline

theorem completed_refresh_original_id {s t : State} {events : List Event} {i : Nat}
    {endpoint : Discv5.ENREndpoint.Endpoint}
    (entry : Entry s enr) (children : CheckedChildren) (complete : Completed s t events)
    (decision : reference (view s) (decodedRecord s enr) = .refresh i endpoint) :
    Discv5.Copy.ARM64.readBytes t.mem (slotAddress (view s) i) 32 =
      Discv5.Copy.ARM64.readBytes s.mem (enrBase s) 32 := by
  have materialized := ((complete_and_progress entry children).1 t events complete).effects
  rw [decision] at materialized
  obtain ⟨fit,prepared,frame,_,stored,_⟩ := materialized
  rw [decision] at stored
  change t.mem = writeRecord s enr i prepared at stored
  rw [stored]
  exact writeRecord_original_id entry fit frame.commit

theorem completed_install_original_id {s t : State} {events : List Event} {i : Nat}
    {marker bucket : BitVec 8} {endpoint : Discv5.ENREndpoint.Endpoint}
    (entry : Entry s enr) (children : CheckedChildren) (complete : Completed s t events)
    (decision : reference (view s) (decodedRecord s enr) = .install i marker bucket endpoint) :
    Discv5.Copy.ARM64.readBytes t.mem (slotAddress (view s) i) 32 =
      Discv5.Copy.ARM64.readBytes s.mem (enrBase s) 32 := by
  have materialized := ((complete_and_progress entry children).1 t events complete).effects
  rw [decision] at materialized
  obtain ⟨fit,prepared,frame,_,stored,_⟩ := materialized
  rw [decision] at stored
  change t.mem = writeRecord s enr i (refreshedSchedule s (stampSlot s i
    (tagSlot s i (selectedBucket s enr) (Discv5.Zero.ARM64.fill prepared (slotAddress (view s) i) 448)))) at stored
  rw [stored]
  exact writeRecord_original_id entry fit (installMemory_frame entry fit frame)

theorem completed_refresh_provenance {s t : State} {events : List Event} {i : Nat}
    {endpoint : Discv5.ENREndpoint.Endpoint}
    (entry : Entry s enr) (children : CheckedChildren) (complete : Completed s t events)
    (decision : reference (view s) (decodedRecord s enr) = .refresh i endpoint) :
    NativePayloadProvenance s enr t.mem i :=
  ⟨entry.provenance,completed_refresh_original_id entry children complete decision,
    completed_refresh_original_key entry children complete decision,
    completed_refresh_original_bytes entry children complete decision⟩

theorem completed_install_provenance {s t : State} {events : List Event} {i : Nat}
    {marker bucket : BitVec 8} {endpoint : Discv5.ENREndpoint.Endpoint}
    (entry : Entry s enr) (children : CheckedChildren) (complete : Completed s t events)
    (decision : reference (view s) (decodedRecord s enr) = .install i marker bucket endpoint) :
    NativePayloadProvenance s enr t.mem i :=
  ⟨entry.provenance,completed_install_original_id entry children complete decision,
    completed_install_original_key entry children complete decision,
    completed_install_original_bytes entry children complete decision⟩

end Discv5.NodeAdd.ARM64

namespace Discv5.NodeAdd.ARM64
open Arm64 Discv5.Baseline

/-- On either successful write route, the returned pointer identifies the slot
whose checked-record identity, public key and original bytes were preserved. -/
theorem completed_write_provenance {s t : State} {events : List Event} {i : Nat}
    (entry : Entry s enr) (children : CheckedChildren) (complete : Completed s t events)
    (written : (∃ endpoint, reference (view s) (decodedRecord s enr) = .refresh i endpoint) ∨
      (∃ marker bucket endpoint, reference (view s) (decodedRecord s enr) = .install i marker bucket endpoint)) :
    t.readReg64 .x0 = slotAddress (view s) i ∧ NativePayloadProvenance s enr t.mem i := by
  have executed := (complete_and_progress entry children).1 t events complete
  rcases written with ⟨endpoint,decision⟩ | ⟨marker,bucket,endpoint,decision⟩
  · exact ⟨by simpa [decision,resultFor] using executed.value,
      completed_refresh_provenance entry children complete decision⟩
  · exact ⟨by simpa [decision,resultFor] using executed.value,
      completed_install_provenance entry children complete decision⟩

end Discv5.NodeAdd.ARM64

namespace Discv5.NodeAdd.ARM64
open Arm64 Discv5.Baseline

/-- The wrapper contains no system, indirect-branch, or other modeled
external-effect instruction. Linked child calls are accounted for separately. -/
theorem wrapper_local_effects :
    ∀ instruction ∈ instructions, Discv5.NodeFind.ARM64.hasLocalEffectsOnly instruction = true := by
  decide +kernel

theorem wrapper_no_external_hooks (base pc : Address) :
    (program base).externAt? pc = none := rfl

end Discv5.NodeAdd.ARM64

namespace Discv5.NodeAdd.ARM64
open Arm64 Discv5.Baseline

/-- Later metadata and payload writes preserve the copied endpoint. -/
theorem writeRecord_endpoint_readback (s : State) (enr : EthLib.Networking.Enr.Enr) (i : Nat) (m : Memory)
    (bound : recordLength s ≤ 300) :
    let a := slotAddress (view s) i
    let b := m.writeBytes a (Discv5.Copy.ARM64.readBytes m (enrBase s) 32)
    let c := b.writeBytes (a+32#64) (Discv5.Copy.ARM64.readBytes b (enrBase s+32#64) 33)
    Discv5.Copy.ARM64.readBytes (writeRecord s enr i m) (a+72#64) 32 =
      Discv5.Copy.ARM64.readBytes c (endpointBase s) 32 := by
  let a := slotAddress (view s) i
  let b := m.writeBytes a (Discv5.Copy.ARM64.readBytes m (enrBase s) 32)
  let c := b.writeBytes (a+32#64) (Discv5.Copy.ARM64.readBytes b (enrBase s+32#64) 33)
  let endpoint := Discv5.Copy.ARM64.readBytes c (endpointBase s) 32
  let d := c.writeBytes (a+72#64) endpoint
  let e := d.write64 (a+112#64) (incomingSequence enr)
  let f := e.write64 (a+136#64) (recordLengthWord s)
  let payload := Discv5.Copy.ARM64.readBytes f (payloadBase s) (recordLength s)
  have payloadLen : payload.length = recordLength s := Discv5.Copy.ARM64.readBytes_length _ _ _
  have endpointLen : endpoint.length = 32 := Discv5.Copy.ARM64.readBytes_length _ _ _
  change Discv5.Copy.ARM64.readBytes (f.writeBytes (a+144#64) payload) (a+72#64) 32 = endpoint
  rw [slot_read_after_bytes f a 72 32 144 payload (by decide) (by rw [payloadLen]; omega) (by left; decide)]
  change Discv5.Copy.ARM64.readBytes (e.write64 (a+136#64) (recordLengthWord s)) (a+72#64) 32 = endpoint
  rw [slot_read_after_word e a 72 32 136 (recordLengthWord s) (by decide) (by decide) (by left; decide)]
  change Discv5.Copy.ARM64.readBytes (d.write64 (a+112#64) (incomingSequence enr)) (a+72#64) 32 = endpoint
  rw [slot_read_after_word d a 72 32 112 (incomingSequence enr) (by decide) (by decide) (by left; decide)]
  change Discv5.Copy.ARM64.readBytes (c.writeBytes (a+72#64) endpoint) (a+72#64) 32 = endpoint
  have h := Discv5.Copy.ARM64.read_written c (a+72#64) endpoint (by rw [endpointLen]; decide)
  rwa [endpointLen] at h

end Discv5.NodeAdd.ARM64

namespace Discv5.NodeAdd.ARM64
open Arm64 Discv5.Baseline
open Discv5.Bucket.ARM64 (read64_bytes read64_write64)

/-- The two native metadata words retain their incoming values. -/
theorem writeRecord_metadata (s : State) (enr : EthLib.Networking.Enr.Enr) (i : Nat) (m : Memory)
    (bound : recordLength s ≤ 300) :
    let a := slotAddress (view s) i
    (writeRecord s enr i m).read64 (a+112#64) = incomingSequence enr ∧
    (writeRecord s enr i m).read64 (a+136#64) = recordLengthWord s := by
  let a := slotAddress (view s) i
  let b := m.writeBytes a (Discv5.Copy.ARM64.readBytes m (enrBase s) 32)
  let c := b.writeBytes (a+32#64) (Discv5.Copy.ARM64.readBytes b (enrBase s+32#64) 33)
  let d := c.writeBytes (a+72#64) (Discv5.Copy.ARM64.readBytes c (endpointBase s) 32)
  let e := d.write64 (a+112#64) (incomingSequence enr)
  let f := e.write64 (a+136#64) (recordLengthWord s)
  let payload := Discv5.Copy.ARM64.readBytes f (payloadBase s) (recordLength s)
  have payloadLen : payload.length = recordLength s := Discv5.Copy.ARM64.readBytes_length _ _ _
  change (f.writeBytes (a+144#64) payload).read64 (a+112#64) = incomingSequence enr ∧
    (f.writeBytes (a+144#64) payload).read64 (a+136#64) = recordLengthWord s
  constructor
  · rw [read64_bytes, slot_read_after_bytes f a 112 8 144 payload (by decide) (by rw [payloadLen]; omega) (by left; decide)]
    rw [← read64_bytes, show f = e.write64 (a+136#64) (recordLengthWord s) from rfl, read64_bytes,
      slot_read_after_word e a 112 8 136 (recordLengthWord s) (by decide) (by decide) (by left; decide), ← read64_bytes]
    exact read64_write64 d _ _
  · rw [read64_bytes, slot_read_after_bytes f a 136 8 144 payload (by decide) (by rw [payloadLen]; omega) (by left; decide), ← read64_bytes]
    exact read64_write64 e _ _

end Discv5.NodeAdd.ARM64

namespace Discv5.NodeAdd.ARM64
open Arm64 Discv5.Baseline

theorem completed_refresh_metadata {s t : State} {events : List Event} {i : Nat}
    {endpoint : Discv5.ENREndpoint.Endpoint}
    (entry : Entry s enr) (children : CheckedChildren) (complete : Completed s t events)
    (decision : reference (view s) (decodedRecord s enr) = .refresh i endpoint) :
    t.mem.read64 (slotAddress (view s) i+112#64) = incomingSequence enr ∧
    t.mem.read64 (slotAddress (view s) i+136#64) = recordLengthWord s := by
  have materialized := ((complete_and_progress entry children).1 t events complete).effects
  rw [decision] at materialized
  obtain ⟨_,prepared,_,_,stored,_⟩ := materialized
  rw [decision] at stored
  change t.mem = writeRecord s enr i prepared at stored
  rw [stored]
  exact writeRecord_metadata s enr i prepared entry.recordBound.2

theorem completed_install_metadata {s t : State} {events : List Event} {i : Nat}
    {marker bucket : BitVec 8} {endpoint : Discv5.ENREndpoint.Endpoint}
    (entry : Entry s enr) (children : CheckedChildren) (complete : Completed s t events)
    (decision : reference (view s) (decodedRecord s enr) = .install i marker bucket endpoint) :
    t.mem.read64 (slotAddress (view s) i+112#64) = incomingSequence enr ∧
    t.mem.read64 (slotAddress (view s) i+136#64) = recordLengthWord s := by
  have materialized := ((complete_and_progress entry children).1 t events complete).effects
  rw [decision] at materialized
  obtain ⟨_,prepared,_,_,stored,_⟩ := materialized
  rw [decision] at stored
  change t.mem = writeRecord s enr i (refreshedSchedule s (stampSlot s i
    (tagSlot s i (selectedBucket s enr) (Discv5.Zero.ARM64.fill prepared (slotAddress (view s) i) 448)))) at stored
  rw [stored]
  exact writeRecord_metadata s enr i _ entry.recordBound.2

end Discv5.NodeAdd.ARM64

namespace Discv5.NodeAdd.ARM64
open Arm64 Discv5.Baseline
open Discv5.Copy.ARM64 (readBytes readBytes_length)

private theorem readByte_at (m : Memory) (a : Address) (n i : Nat) (within : i < n) :
    (readBytes m a n)[i]'(by rwa [readBytes_length]) = m.read8 (a + BitVec.ofNat 64 i) := by
  induction n generalizing a i with
  | zero => omega
  | succ n ih =>
    cases i with
    | zero => rw [show a + BitVec.ofNat 64 0 = a from BitVec.add_zero _]; rfl
    | succ i =>
      change (readBytes m (a + 1#64) n)[i]'(by rw [readBytes_length]; omega) = m.read8 (a + BitVec.ofNat 64 (i + 1))
      rw [ih _ _ (by omega), BitVec.add_assoc, show 1#64 = BitVec.ofNat 64 1 from rfl, ← BitVec.ofNat_add, Nat.add_comm 1 i]

theorem readByte_of_copied {m n : Memory} {a b : Address} {len i : Nat}
    (within : i < len) (copy : readBytes m a len = readBytes n b len) :
    m.read8 (a + BitVec.ofNat 64 i) = n.read8 (b + BitVec.ofNat 64 i) := by
  have eq := congrArg (fun xs : List (BitVec 8) => xs[i]?) copy
  dsimp only at eq
  rw [List.getElem?_eq_getElem (by rwa [readBytes_length]), List.getElem?_eq_getElem (by rwa [readBytes_length])] at eq
  have read := Option.some.inj eq
  rwa [readByte_at _ _ _ i within, readByte_at _ _ _ i within] at read

theorem endpoint_of_copied {m n : Memory} {a b : Address}
    (copy : readBytes m a 32 = readBytes n b 32) :
    Discv5.ENREndpoint.ARM64.readEndpoint m a = Discv5.ENREndpoint.ARM64.readEndpoint n b := by
  have word (off : Nat) (fit : off+8≤32) :
      m.read64 (a+BitVec.ofNat 64 off) = n.read64 (b+BitVec.ofNat 64 off) := by
    simp only [Memory.read64, BitVec.add_assoc, ← BitVec.ofNat_add]
    repeat' first | rw [readByte_of_copied (m:=m) (n:=n) (a:=a) (b:=b) (by omega) copy]
  unfold Discv5.ENREndpoint.ARM64.readEndpoint
  rw [show a=a+BitVec.ofNat 64 0 by simp, show b=b+BitVec.ofNat 64 0 by simp,word 0 (by decide)]
  simp only [BitVec.add_zero]
  rw [word 8 (by decide),word 16 (by decide),word 24 (by decide)]

end Discv5.NodeAdd.ARM64

namespace Discv5.NodeAdd.ARM64
open Arm64 Discv5.Baseline

theorem endpoint_preserved_by_slot_bytes {s : State} {i off : Nat} {m : Memory}
    (entry : Entry s enr) (fit : i<442) (bytes : List (BitVec 8))
    (space : off+bytes.length≤448) :
    Discv5.ENREndpoint.ARM64.readEndpoint
      (m.writeBytes (slotAddress (view s) i+BitVec.ofNat 64 off) bytes) (endpointBase s) =
    Discv5.ENREndpoint.ARM64.readEndpoint m (endpointBase s) := by
  apply endpoint_readback
  apply endpoint_cells_agree entry
  apply slot_write_keeps_upper entry fit
  intro a outside
  apply Discv5.Copy.ARM64.writeBytes_outside
  intro hit
  apply outside
  exact Discv5.EntrySet.ARM64.within_piece (selectedRegion s i) (slot_region entry fit) space hit

theorem writeRecord_endpoint {s : State} {m : Memory} {i : Nat}
    (entry : Entry s enr) (fit : i<442) :
    Discv5.ENREndpoint.ARM64.readEndpoint (writeRecord s enr i m)
      (slotAddress (view s) i+72#64) = Discv5.ENREndpoint.ARM64.readEndpoint m (endpointBase s) := by
  let a := slotAddress (view s) i
  let id := Discv5.Copy.ARM64.readBytes m (enrBase s) 32
  let b := m.writeBytes a id
  let key := Discv5.Copy.ARM64.readBytes b (enrBase s+32#64) 33
  let c := b.writeBytes (a+32#64) key
  have copied : Discv5.Copy.ARM64.readBytes (writeRecord s enr i m) (a+72#64) 32 =
      Discv5.Copy.ARM64.readBytes c (endpointBase s) 32 :=
    writeRecord_endpoint_readback s enr i m entry.recordBound.2
  have first : Discv5.ENREndpoint.ARM64.readEndpoint b (endpointBase s) =
      Discv5.ENREndpoint.ARM64.readEndpoint m (endpointBase s) := by
    have h := endpoint_preserved_by_slot_bytes entry fit (off:=0) (m:=m) id (by simp [id, Discv5.Copy.ARM64.readBytes_length])
    simpa [b,a] using h
  have second : Discv5.ENREndpoint.ARM64.readEndpoint c (endpointBase s) =
      Discv5.ENREndpoint.ARM64.readEndpoint b (endpointBase s) := by
    have h := endpoint_preserved_by_slot_bytes entry fit (off:=32) (m:=b) key (by simp [key, Discv5.Copy.ARM64.readBytes_length])
    simpa [c,a] using h
  exact (endpoint_of_copied copied).trans (second.trans first)

end Discv5.NodeAdd.ARM64

namespace Discv5.NodeAdd.ARM64
open Arm64 Discv5.Baseline

theorem completed_refresh_endpoint {s t : State} {events : List Event} {i : Nat}
    {endpoint : Discv5.ENREndpoint.Endpoint}
    (entry : Entry s enr) (children : CheckedChildren) (complete : Completed s t events)
    (decision : reference (view s) (decodedRecord s enr) = .refresh i endpoint) :
    Discv5.ENREndpoint.ARM64.readEndpoint t.mem (slotAddress (view s) i+72#64) = endpoint := by
  have materialized := ((complete_and_progress entry children).1 t events complete).effects
  rw [decision] at materialized
  obtain ⟨fit,prepared,_,ep,stored,_⟩ := materialized
  rw [decision] at stored
  change t.mem = writeRecord s enr i prepared at stored
  rw [stored, writeRecord_endpoint entry fit, ep]

end Discv5.NodeAdd.ARM64

namespace Discv5.NodeAdd.ARM64
open Arm64 Discv5.Baseline
open Discv5.Bucket.ARM64 (write64_bytes wordBytes)

theorem endpoint_preserved_by_slot_word {s : State} {i off : Nat} {m : Memory}
    (entry : Entry s enr) (fit : i<442) (word : Address) (space : off+8≤448) :
    Discv5.ENREndpoint.ARM64.readEndpoint
      (m.write64 (slotAddress (view s) i+BitVec.ofNat 64 off) word) (endpointBase s) =
    Discv5.ENREndpoint.ARM64.readEndpoint m (endpointBase s) := by
  rw [write64_bytes]
  exact endpoint_preserved_by_slot_bytes entry fit (wordBytes word) (by simpa [wordBytes] using space)

theorem endpoint_preserved_by_refresh {s : State} {m : Memory} (entry : Entry s enr) :
    Discv5.ENREndpoint.ARM64.readEndpoint (refreshedSchedule s m) (endpointBase s) =
      Discv5.ENREndpoint.ARM64.readEndpoint m (endpointBase s) := by
  unfold refreshedSchedule
  split
  · apply endpoint_readback
    apply endpoint_cells_agree entry
    intro p inside
    rw [write64_bytes]
    apply Discv5.Copy.ARM64.writeBytes_outside
    intro hit
    apply entry.stackSeparate (stateHeader s) (by simp [readRegions]) (prefix_not_stack s) p inside
    apply refresh_in_header entry
    obtain ⟨j,bound,rfl⟩ := hit
    exact Discv5.Bucket.ARM64.offset_in (entry.writeValid (refreshLoan s) (by simp [writeRegions])) bound
  · rfl

set_option maxRecDepth 10000 in
theorem install_endpoint_preserved {s : State} {m : Memory} {i : Nat}
    (entry : Entry s enr) (fit : i<442) :
    Discv5.ENREndpoint.ARM64.readEndpoint
      (refreshedSchedule s (stampSlot s i (tagSlot s i (selectedBucket s enr)
        (Discv5.Zero.ARM64.fill m (slotAddress (view s) i) 448)))) (endpointBase s) =
    Discv5.ENREndpoint.ARM64.readEndpoint m (endpointBase s) := by
  rw [endpoint_preserved_by_refresh entry]
  unfold stampSlot tagSlot
  rw [endpoint_preserved_by_slot_word (off:=128) entry fit (now s) (by decide)]
  rw [endpoint_preserved_by_slot_word (off:=120) entry fit (now s) (by decide)]
  change Discv5.ENREndpoint.ARM64.readEndpoint
    (((Discv5.Zero.ARM64.fill m (slotAddress (view s) i) 448).writeBytes
      (slotAddress (view s) i+104#64) [chosenKind s (selectedBucket s enr)]).writeBytes
      (slotAddress (view s) i+105#64) [(selectedBucket s enr).truncate 8]) (endpointBase s) = _
  rw [endpoint_preserved_by_slot_bytes (off:=105) entry fit _ (by simp)]
  rw [endpoint_preserved_by_slot_bytes (off:=104) entry fit _ (by simp)]
  have h := endpoint_preserved_by_slot_bytes (off:=0) (m:=m) entry fit (List.replicate 448 0) (by simp)
  rw [BitVec.add_zero, ← Discv5.Zero.ARM64.fill] at h
  exact h

theorem completed_install_endpoint {s t : State} {events : List Event} {i : Nat}
    {marker bucket : BitVec 8} {endpoint : Discv5.ENREndpoint.Endpoint}
    (entry : Entry s enr) (children : CheckedChildren) (complete : Completed s t events)
    (decision : reference (view s) (decodedRecord s enr) = .install i marker bucket endpoint) :
    Discv5.ENREndpoint.ARM64.readEndpoint t.mem (slotAddress (view s) i+72#64) = endpoint := by
  have materialized := ((complete_and_progress entry children).1 t events complete).effects
  rw [decision] at materialized
  obtain ⟨fit,prepared,_,ep,stored,_⟩ := materialized
  rw [decision] at stored
  change t.mem = writeRecord s enr i (refreshedSchedule s (stampSlot s i
    (tagSlot s i (selectedBucket s enr) (Discv5.Zero.ARM64.fill prepared (slotAddress (view s) i) 448)))) at stored
  rw [stored, writeRecord_endpoint entry fit, install_endpoint_preserved entry fit, ep]

end Discv5.NodeAdd.ARM64

namespace Discv5.NodeAdd.ARM64
open Arm64 Discv5.Baseline

set_option maxRecDepth 10000
set_option maxHeartbeats 3000000

/-- The record-copy phase preserves marker, bucket and timestamp bytes. -/
theorem writeRecord_preserves_slot_gap (s : State) (enr : EthLib.Networking.Enr.Enr)
    (i : Nat) (m : Memory) (off len : Nat) (bound : recordLength s ≤ 300)
    (gap : (65≤off ∧ off+len≤72) ∨ (104≤off ∧ off+len≤112) ∨
      (120≤off ∧ off+len≤136) ∨ (144+recordLength s≤off ∧ off+len≤448)) :
    Discv5.Copy.ARM64.readBytes (writeRecord s enr i m)
      (slotAddress (view s) i+BitVec.ofNat 64 off) len =
    Discv5.Copy.ARM64.readBytes m (slotAddress (view s) i+BitVec.ofNat 64 off) len := by
  let a := slotAddress (view s) i
  let id := Discv5.Copy.ARM64.readBytes m (enrBase s) 32
  let b := m.writeBytes a id
  let key := Discv5.Copy.ARM64.readBytes b (enrBase s+32#64) 33
  let c := b.writeBytes (a+32#64) key
  let endpoint := Discv5.Copy.ARM64.readBytes c (endpointBase s) 32
  let d := c.writeBytes (a+72#64) endpoint
  let e := d.write64 (a+112#64) (incomingSequence enr)
  let f := e.write64 (a+136#64) (recordLengthWord s)
  let payload := Discv5.Copy.ARM64.readBytes f (payloadBase s) (recordLength s)
  have payloadLen : payload.length = recordLength s := Discv5.Copy.ARM64.readBytes_length _ _ _
  have endpointLen : endpoint.length = 32 := Discv5.Copy.ARM64.readBytes_length _ _ _
  have keyLen : key.length = 33 := Discv5.Copy.ARM64.readBytes_length _ _ _
  have idLen : id.length = 32 := Discv5.Copy.ARM64.readBytes_length _ _ _
  change Discv5.Copy.ARM64.readBytes (f.writeBytes (a+144#64) payload) (a+BitVec.ofNat 64 off) len = _
  rw [slot_read_after_bytes f a off len 144 payload (by omega) (by rw [payloadLen]; omega) (by rw [payloadLen]; omega)]
  change Discv5.Copy.ARM64.readBytes (e.write64 (a+136#64) (recordLengthWord s)) (a+BitVec.ofNat 64 off) len = _
  rw [slot_read_after_word e a off len 136 (recordLengthWord s) (by omega) (by decide) (by omega)]
  change Discv5.Copy.ARM64.readBytes (d.write64 (a+112#64) (incomingSequence enr)) (a+BitVec.ofNat 64 off) len = _
  rw [slot_read_after_word d a off len 112 (incomingSequence enr) (by omega) (by decide) (by omega)]
  change Discv5.Copy.ARM64.readBytes (c.writeBytes (a+72#64) endpoint) (a+BitVec.ofNat 64 off) len = _
  rw [slot_read_after_bytes c a off len 72 endpoint (by omega) (by rw [endpointLen]; decide) (by rw [endpointLen]; omega)]
  change Discv5.Copy.ARM64.readBytes (b.writeBytes (a+32#64) key) (a+BitVec.ofNat 64 off) len = _
  rw [slot_read_after_bytes b a off len 32 key (by omega) (by rw [keyLen]; decide) (by rw [keyLen]; omega)]
  have last := slot_read_after_bytes m a off len 0 id (by omega) (by rw [idLen]; decide) (by rw [idLen]; omega)
  simpa only [BitVec.add_zero] using last

end Discv5.NodeAdd.ARM64

namespace Discv5.NodeAdd.ARM64
open Arm64 Discv5.Baseline
open Discv5.Bucket.ARM64 (write64_bytes wordBytes)

theorem refresh_preserves_slot_bytes {s : State} {i off len : Nat} {m : Memory}
    (entry : Entry s enr) (fit : i<442) (bound : off+len≤448) :
    Discv5.Copy.ARM64.readBytes (refreshedSchedule s m)
      (slotAddress (view s) i+BitVec.ofNat 64 off) len =
    Discv5.Copy.ARM64.readBytes m (slotAddress (view s) i+BitVec.ofNat 64 off) len := by
  unfold refreshedSchedule
  split
  · rw [write64_bytes]
    apply Discv5.Copy.ARM64.readBytes_outside
    intro p hit refresh
    apply refresh_apart entry fit p
    · obtain ⟨j,jfit,rfl⟩ := refresh
      exact Discv5.Bucket.ARM64.offset_in (entry.writeValid (refreshLoan s) (by simp [writeRegions])) jfit
    · exact Discv5.EntrySet.ARM64.within_piece (selectedRegion s i) (slot_region entry fit) bound hit
  · rfl

theorem install_slot_timestamps {s : State} {i : Nat} {m : Memory} (entry : Entry s enr) (fit : i<442) :
    let installed := refreshedSchedule s (stampSlot s i (tagSlot s i (selectedBucket s enr)
      (Discv5.Zero.ARM64.fill m (slotAddress (view s) i) 448)))
    installed.read64 (slotAddress (view s) i+120#64) = now s ∧
    installed.read64 (slotAddress (view s) i+128#64) = now s := by
  let a := slotAddress (view s) i
  let z := Discv5.Zero.ARM64.fill m a 448
  let tag := tagSlot s i (selectedBucket s enr) z
  let left := tag.write64 (a+120#64) (now s)
  let both := left.write64 (a+128#64) (now s)
  change (refreshedSchedule s both).read64 (a+120#64) = now s ∧
    (refreshedSchedule s both).read64 (a+128#64) = now s
  constructor
  · rw [Discv5.Bucket.ARM64.read64_bytes, refresh_preserves_slot_bytes (off:=120) (len:=8) entry fit (by decide)]
    change Discv5.Bucket.ARM64.packed (Discv5.Copy.ARM64.readBytes (left.write64 (a+128#64) (now s)) (a+120#64) 8) = now s
    rw [slot_read_after_word left a 120 8 128 (now s) (by decide) (by decide) (by left; decide), ← Discv5.Bucket.ARM64.read64_bytes]
    exact Discv5.Bucket.ARM64.read64_write64 tag _ _
  · rw [Discv5.Bucket.ARM64.read64_bytes, refresh_preserves_slot_bytes (off:=128) (len:=8) entry fit (by decide), ← Discv5.Bucket.ARM64.read64_bytes]
    exact Discv5.Bucket.ARM64.read64_write64 left _ _

end Discv5.NodeAdd.ARM64

namespace Discv5.NodeAdd.ARM64
open Arm64 Discv5.Baseline

theorem completed_install_timestamps {s t : State} {events : List Event} {i : Nat}
    {marker bucket : BitVec 8} {endpoint : Discv5.ENREndpoint.Endpoint}
    (entry : Entry s enr) (children : CheckedChildren) (complete : Completed s t events)
    (decision : reference (view s) (decodedRecord s enr) = .install i marker bucket endpoint) :
    t.mem.read64 (slotAddress (view s) i+120#64) = now s ∧
    t.mem.read64 (slotAddress (view s) i+128#64) = now s := by
  have materialized := ((complete_and_progress entry children).1 t events complete).effects
  rw [decision] at materialized
  obtain ⟨fit,prepared,_,_,stored,_⟩ := materialized
  rw [decision] at stored
  let installed := refreshedSchedule s (stampSlot s i (tagSlot s i (selectedBucket s enr)
    (Discv5.Zero.ARM64.fill prepared (slotAddress (view s) i) 448)))
  change t.mem = writeRecord s enr i installed at stored
  rw [stored]
  have result := install_slot_timestamps (m:=prepared) entry fit
  constructor
  · rw [Discv5.Bucket.ARM64.read64_bytes,
      writeRecord_preserves_slot_gap s enr i installed 120 8 entry.recordBound.2 (by right; right; left; omega),
      ← Discv5.Bucket.ARM64.read64_bytes]
    exact result.1
  · rw [Discv5.Bucket.ARM64.read64_bytes,
      writeRecord_preserves_slot_gap s enr i installed 128 8 entry.recordBound.2 (by right; right; left; omega),
      ← Discv5.Bucket.ARM64.read64_bytes]
    exact result.2

end Discv5.NodeAdd.ARM64

namespace Discv5.NodeAdd.ARM64
open Arm64 Discv5.Baseline

theorem install_slot_tags {s : State} {i : Nat} {m : Memory} (entry : Entry s enr) (fit : i<442) :
    let installed := refreshedSchedule s (stampSlot s i (tagSlot s i (selectedBucket s enr)
      (Discv5.Zero.ARM64.fill m (slotAddress (view s) i) 448)))
    Discv5.Copy.ARM64.readBytes installed (slotAddress (view s) i+104#64) 2 =
      [chosenKind s (selectedBucket s enr), (selectedBucket s enr).truncate 8] := by
  let a := slotAddress (view s) i
  let z := Discv5.Zero.ARM64.fill m a 448
  let tag := tagSlot s i (selectedBucket s enr) z
  let left := tag.write64 (a+120#64) (now s)
  let both := left.write64 (a+128#64) (now s)
  change Discv5.Copy.ARM64.readBytes (refreshedSchedule s both) (a+104#64) 2 = _
  rw [refresh_preserves_slot_bytes (off:=104) (len:=2) entry fit (by decide)]
  change Discv5.Copy.ARM64.readBytes (left.write64 (a+128#64) (now s)) (a+104#64) 2 = _
  rw [slot_read_after_word left a 104 2 128 (now s) (by decide) (by decide) (by left; decide)]
  change Discv5.Copy.ARM64.readBytes (tag.write64 (a+120#64) (now s)) (a+104#64) 2 = _
  rw [slot_read_after_word tag a 104 2 120 (now s) (by decide) (by decide) (by left; decide)]
  have shape : tag = z.writeBytes (a+104#64)
      [chosenKind s (selectedBucket s enr), (selectedBucket s enr).truncate 8] := by
    simp [tag,tagSlot,a,Memory.writeBytes,BitVec.add_assoc]
  rw [shape]
  exact Discv5.Copy.ARM64.read_written z (a+104#64) _ (by simp)

theorem completed_install_tags {s t : State} {events : List Event} {i : Nat}
    {marker bucket : BitVec 8} {endpoint : Discv5.ENREndpoint.Endpoint}
    (entry : Entry s enr) (children : CheckedChildren) (complete : Completed s t events)
    (decision : reference (view s) (decodedRecord s enr) = .install i marker bucket endpoint) :
    Discv5.Copy.ARM64.readBytes t.mem (slotAddress (view s) i+104#64) 2 =
      [chosenKind s (selectedBucket s enr), (selectedBucket s enr).truncate 8] := by
  have materialized := ((complete_and_progress entry children).1 t events complete).effects
  rw [decision] at materialized
  obtain ⟨fit,prepared,_,_,stored,_⟩ := materialized
  rw [decision] at stored
  let installed := refreshedSchedule s (stampSlot s i (tagSlot s i (selectedBucket s enr)
    (Discv5.Zero.ARM64.fill prepared (slotAddress (view s) i) 448)))
  change t.mem = writeRecord s enr i installed at stored
  rw [stored, writeRecord_preserves_slot_gap s enr i installed 104 2 entry.recordBound.2 (by right; left; omega)]
  exact install_slot_tags entry fit

end Discv5.NodeAdd.ARM64

namespace Discv5.NodeAdd.ARM64
open Arm64 Discv5.Baseline

theorem install_decision_tags {s : State} {i : Nat} {marker bucket : BitVec 8}
    {endpoint : Discv5.ENREndpoint.Endpoint} (entry : Entry s enr)
    (decision : reference (view s) (decodedRecord s enr) = .install i marker bucket endpoint) :
    marker = chosenKind s (selectedBucket s enr) ∧ bucket = (selectedBucket s enr).truncate 8 := by
  rw [reference_route entry] at decision
  repeat' split at decision
  all_goals simp_all

theorem completed_install_reference_tags {s t : State} {events : List Event} {i : Nat}
    {marker bucket : BitVec 8} {endpoint : Discv5.ENREndpoint.Endpoint}
    (entry : Entry s enr) (children : CheckedChildren) (complete : Completed s t events)
    (decision : reference (view s) (decodedRecord s enr) = .install i marker bucket endpoint) :
    Discv5.Copy.ARM64.readBytes t.mem (slotAddress (view s) i+104#64) 2 = [marker,bucket] := by
  obtain ⟨rfl,rfl⟩ := install_decision_tags entry decision
  exact completed_install_tags entry children complete decision

end Discv5.NodeAdd.ARM64

namespace Discv5.NodeAdd.ARM64
open Arm64 Discv5.Baseline

theorem install_slot_padding {s : State} {i n : Nat} {m : Memory} (entry : Entry s enr) (fit : i<442)
    (padding : (65≤n ∧ n<72) ∨ (106≤n ∧ n<112) ∨ (144+recordLength s≤n ∧ n<448)) :
    let installed := refreshedSchedule s (stampSlot s i (tagSlot s i (selectedBucket s enr)
      (Discv5.Zero.ARM64.fill m (slotAddress (view s) i) 448)))
    installed.read8 (slotAddress (view s) i+BitVec.ofNat 64 n) = 0 := by
  let a := slotAddress (view s) i
  let z := Discv5.Zero.ARM64.fill m a 448
  let b := z.write8 (a+104#64) (chosenKind s (selectedBucket s enr))
  let c := b.write8 (a+105#64) ((selectedBucket s enr).truncate 8)
  let d := c.write64 (a+120#64) (now s)
  let e := d.write64 (a+128#64) (now s)
  have cleared : z.read8 (a+BitVec.ofNat 64 n)=0 :=
    Discv5.Zero.ARM64.fill_zero m a _ ⟨n,by omega,rfl⟩
  have stable : Discv5.Copy.ARM64.readBytes (refreshedSchedule s e) (a+BitVec.ofNat 64 n) 1 =
      Discv5.Copy.ARM64.readBytes z (a+BitVec.ofNat 64 n) 1 := by
    rw [refresh_preserves_slot_bytes (off:=n) (len:=1) entry fit (by omega)]
    change Discv5.Copy.ARM64.readBytes (d.write64 (a+128#64) (now s)) (a+BitVec.ofNat 64 n) 1 = _
    rw [slot_read_after_word d a n 1 128 (now s) (by omega) (by decide) (by omega)]
    change Discv5.Copy.ARM64.readBytes (c.write64 (a+120#64) (now s)) (a+BitVec.ofNat 64 n) 1 = _
    rw [slot_read_after_word c a n 1 120 (now s) (by omega) (by decide) (by omega)]
    change Discv5.Copy.ARM64.readBytes (b.writeBytes (a+105#64) [(selectedBucket s enr).truncate 8]) (a+BitVec.ofNat 64 n) 1 = _
    rw [slot_read_after_bytes b a n 1 105 _ (by omega) (by simp) (by simp; omega)]
    have h := slot_read_after_bytes z a n 1 104 [chosenKind s (selectedBucket s enr)] (by omega) (by simp) (by simp; omega)
    exact h
  have value := congrArg List.head? stable
  simpa [Discv5.Copy.ARM64.readBytes,cleared] using value

theorem completed_install_padding {s t : State} {events : List Event} {i n : Nat}
    {marker bucket : BitVec 8} {endpoint : Discv5.ENREndpoint.Endpoint}
    (entry : Entry s enr) (children : CheckedChildren) (complete : Completed s t events)
    (decision : reference (view s) (decodedRecord s enr) = .install i marker bucket endpoint)
    (padding : (65≤n ∧ n<72) ∨ (106≤n ∧ n<112) ∨ (144+recordLength s≤n ∧ n<448)) :
    t.mem.read8 (slotAddress (view s) i+BitVec.ofNat 64 n) = 0 := by
  have materialized := ((complete_and_progress entry children).1 t events complete).effects
  rw [decision] at materialized
  obtain ⟨fit,prepared,_,_,stored,_⟩ := materialized
  rw [decision] at stored
  let installed := refreshedSchedule s (stampSlot s i (tagSlot s i (selectedBucket s enr)
    (Discv5.Zero.ARM64.fill prepared (slotAddress (view s) i) 448)))
  change t.mem = writeRecord s enr i installed at stored
  have stable := writeRecord_preserves_slot_gap s enr i installed n 1 entry.recordBound.2 (by omega)
  have byteEq := congrArg List.head? stable
  have paddingZero := install_slot_padding (m:=prepared) entry fit padding
  rw [stored]
  have same : (writeRecord s enr i installed).read8 (slotAddress (view s) i+BitVec.ofNat 64 n) =
      installed.read8 (slotAddress (view s) i+BitVec.ofNat 64 n) := by
    simpa [Discv5.Copy.ARM64.readBytes] using byteEq
  exact same.trans paddingZero

end Discv5.NodeAdd.ARM64

namespace Discv5.NodeAdd.ARM64
open Arm64 Discv5.Baseline

theorem completed_refresh_unchanged_gaps {s t : State} {events : List Event} {i off len : Nat}
    {endpoint : Discv5.ENREndpoint.Endpoint}
    (entry : Entry s enr) (children : CheckedChildren) (complete : Completed s t events)
    (decision : reference (view s) (decodedRecord s enr) = .refresh i endpoint)
    (gap : (65≤off ∧ off+len≤72) ∨ (104≤off ∧ off+len≤112) ∨
      (120≤off ∧ off+len≤136) ∨ (144+recordLength s≤off ∧ off+len≤448)) :
    Discv5.Copy.ARM64.readBytes t.mem (slotAddress (view s) i+BitVec.ofNat 64 off) len =
      Discv5.Copy.ARM64.readBytes s.mem (slotAddress (view s) i+BitVec.ofNat 64 off) len := by
  have materialized := ((complete_and_progress entry children).1 t events complete).effects
  rw [decision] at materialized
  obtain ⟨fit,prepared,frame,_,stored,_⟩ := materialized
  rw [decision] at stored
  change t.mem = writeRecord s enr i prepared at stored
  rw [stored,writeRecord_preserves_slot_gap s enr i prepared off len entry.recordBound.2 gap]
  apply copied_bytes_agree
  intro p inside
  apply frame.regionCells entry (r:=tableLoan s) (by simp [readRegions]) (table_not_stack s)
  apply selected_table entry fit
  exact Discv5.EntrySet.ARM64.within_piece (selectedRegion s i) (slot_region entry fit) (by change off+len≤448; omega) inside

end Discv5.NodeAdd.ARM64
