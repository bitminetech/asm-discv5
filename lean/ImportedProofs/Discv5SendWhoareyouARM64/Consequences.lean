import Requirements.Discv5SendWhoareyouARM64
import ImportedProofs.Discv5SendWhoareyouARM64.WholeSchedule
import ImportedProofs.Discv5SendWhoareyouARM64.PublicTrace

namespace Discv5.SendWhoareyou.ARM64

open Arm64 Crypto.ARM64.Imported Crypto.AES128CTR.ARM64 Crypto.Baseline
open Crypto.HMACSHA256 (regionSlice regionSlice_inside regionSlice_valid)

def stationaryPeers (permission : BorrowScope) : BorrowEnvironment permission (fun _ => True) where
  advance := fun _ s => s
  event := fun _ _ => ⟨fun _ => False, fun _ => False, fun _ => False, fun _ => False⟩
  cpu := fun _ _ => rfl
  cells := fun _ _ _ _ _ => rfl
  accesses := fun _ _ _ => ⟨fun _ _ h => h, fun _ _ h => h, fun _ _ h => h, fun _ _ h => h⟩

theorem disclosure_of_result {s t : State} {challenge : Challenge}
    (result : Result s t challenge) : disclosureFrame s t challenge := by
  intro p outside undisclosed
  unfold Result at result
  split at result
  · exact result p outside
  · rename_i record picked
    exact result.2 p outside (undisclosed record picked).1 (undisclosed record picked).2

theorem record_protected {s : State} {copy ctr send : Address} {calls : CallWords}
    {challenge : Challenge} {actual : Nat} {record : Discv5.SendPacket.Send}
    (entry : Entry s copy ctr send calls challenge actual)
    (written : reference (Discv5.Action.ARM64.capacity s) (Discv5.Action.ARM64.used s) challenge = some record) :
    (∀ p, (actionRecord s).Contains p → (scope s copy ctr send calls).protected p) ∧
      (∀ p, (actionCount s).Contains p → (scope s copy ctr send calls).protected p) := by
  let cap := Discv5.Action.ARM64.capacity s
  let used := Discv5.Action.ARM64.used s
  have room : 120 ≤ cap - Discv5.Action.bufferHeader - used := by
    apply Nat.le_of_not_gt
    intro h
    rw [reference_short cap used challenge h] at written
    cases written
  have usedFits := entry.queue.usedFits
  rw [← entry.queue.capacity] at usedFits
  have within : Discv5.Action.bufferHeader + used + 120 ≤ cap := by
    dsimp [cap, used] at *
    omega
  refine ⟨?_, ?_⟩
  · intro p h
    exact .inr (.inr (.inr (regionSlice_inside (actionBuffer s)
      (Discv5.Action.bufferHeader + used) 120 entry.queue.valid within p h)))
  · intro p h
    exact .inr (.inr (.inr (regionSlice_inside (actionBuffer s) 16 8 entry.queue.valid
      (by change 16 + 8 ≤ cap; change 24 + used ≤ cap at usedFits; omega) p h)))

theorem scheduled_publication {s t u : State} {copy ctr send : Address} {calls : CallWords}
    {challenge : Challenge} {actual : Nat}
    (entry : Entry s copy ctr send calls challenge actual) (result : Result s t challenge)
    (memory : SameCellsOn (scope s copy ctr send calls).protected t.mem u.mem) :
    ScheduledPublication s u challenge := by
  intro record written
  obtain ⟨recordProtected, countProtected⟩ := record_protected entry written
  unfold Result at result
  rw [written] at result
  obtain ⟨count, head, addr, length, data, padding⟩ := result.1
  have countFits : (actionCount s).Valid := by
    have valid := entry.queue.valid
    have lower := entry.queue.usedFits
    change (Discv5.Action.ARM64.buffer s + 16#64).toNat + 8 ≤ 2 ^ 64
    exact (regionSlice_valid (actionBuffer s) 16 8 valid
      (by rw [← entry.queue.capacity] at lower; change 24 + Discv5.Action.ARM64.used s ≤ _ at lower; change 16 + 8 ≤ Discv5.Action.ARM64.capacity s; omega))
  have actionFits : (actionRecord s).Valid := by
    have room : 120 ≤ Discv5.Action.ARM64.capacity s - Discv5.Action.bufferHeader - Discv5.Action.ARM64.used s := by
      apply Nat.le_of_not_gt
      intro h
      rw [reference_short _ _ challenge h] at written
      cases written
    have fit := entry.queue.usedFits
    rw [← entry.queue.capacity] at fit
    exact regionSlice_valid (actionBuffer s) _ 120 entry.queue.valid (by
      change Discv5.Action.bufferHeader + Discv5.Action.ARM64.used s + 120 ≤ Discv5.Action.ARM64.capacity s
      omega)
  have countWord : t.mem.read64 (actionCount s).base = u.mem.read64 (actionCount s).base :=
    Crypto.HMACSHA256.ARM64.read64_eq_of_cells _ (fun i =>
      memory _ (countProtected _ (Discv5.Bucket.ARM64.offset_in countFits i.isLt)))
  have byte (i : Nat) (hi : i < 120) :
      u.mem.read8 ((actionRecord s).base + BitVec.ofNat 64 i) =
        t.mem.read8 ((actionRecord s).base + BitVec.ofNat 64 i) := by
    unfold Memory.read8
    rw [memory _ (recordProtected _ (Discv5.Bucket.ARM64.offset_in actionFits hi))]
  have lengthWord : t.mem.read64 ((actionRecord s).base + BitVec.ofNat 64 Discv5.SendPacket.lengthOffset) =
      u.mem.read64 ((actionRecord s).base + BitVec.ofNat 64 Discv5.SendPacket.lengthOffset) := by
    apply Crypto.HMACSHA256.ARM64.read64_eq_of_cells
    intro i
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]
    apply memory _ (recordProtected _ (Discv5.Bucket.ARM64.offset_in actionFits _))
    have le := i.isLt
    change 48 + i.val < 120
    omega
  have packetSize : record.packet.size = 63 := by
    rw [reference_agrees] at written
    unfold Discv5.SendPacket.reference at written
    cases h : Discv5.Action.reference (Discv5.Action.ARM64.capacity s) (Discv5.Action.ARM64.used s)
      (Discv5.SendPacket.length challenge.wireBytes.size) Discv5.SendPacket.kind <;> rw [h] at written
    · contradiction
    · cases written
      exact wire_size challenge
  refine ⟨countWord.symm.trans count,
    fun i hi => (byte i (by change i < 16 at hi; omega)).trans (head i hi),
    fun i => (byte _ (by have n := i.isLt; change 16 + i.val < 120; omega)).trans (addr i),
    lengthWord.symm.trans length, ?_, ?_⟩
  · intro i hi
    have n := packetSize
    exact (byte _ (by change 56 + i < 120; omega)).trans (data i hi)
  · intro i lo hi
    have fit : Discv5.SendPacket.length record.packet.size = 120 := by rw [packetSize]; decide
    exact (byte i (by omega)).trans (padding i lo hi)

theorem serial_public {s t u v : State} {copy ctr send : Address} {calls : CallWords}
    {left right : Challenge} {actual : Nat} {a b : Transcript}
    (first : Entry s copy ctr send calls left actual) (second : Entry t copy ctr send calls right actual)
    (same : SamePublic s t) (ran : Serial s u copy ctr send calls a) (ran' : Serial t v copy ctr send calls b) :
    a = b := by
  obtain ⟨_, l⟩ := ran
  obtain ⟨_, r⟩ := ran'
  obtain ⟨sOut, sTrace, sMid, sRun, sCalls, _, sABI, _, sFacts⟩ := serial_execution first
  obtain ⟨tOut, tTrace, tMid, tRun, tCalls, _, tABI, _, tFacts⟩ := serial_execution second
  have lEq := (execution_unique sCalls sRun l first.prep.maskResumeOutside).2.1
  have rEq := (execution_unique tCalls tRun r second.prep.maskResumeOutside).2.1
  exact lEq.symm.trans ((execution_public_trace same first second sRun tRun sCalls tCalls sFacts tFacts sABI tABI).trans rEq)

theorem serial_reference {s t : State} {copy ctr send : Address} {calls : CallWords}
    {challenge : Challenge} {actual : Nat} {trace : Transcript}
    (entry : Entry s copy ctr send calls challenge actual) (ran : Serial s t copy ctr send calls trace) :
    Result s t challenge := by
  obtain ⟨_, path⟩ := ran
  obtain ⟨final, log, mid, checked, admitted, result, _, _, _⟩ := serial_execution entry
  obtain ⟨rfl, _, _⟩ := execution_unique admitted checked path entry.prep.maskResumeOutside
  exact result

end Discv5.SendWhoareyou.ARM64
