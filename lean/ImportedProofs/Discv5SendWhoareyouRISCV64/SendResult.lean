import ImportedProofs.Discv5SendWhoareyouRISCV64.SendQueueHeader

namespace Discv5.SendWhoareyou.RISCV64

open LeanRV64D
open Crypto.RISCV64 Crypto.RISCV64.SailPort
open Discv5.Reseed.RISCV64
open Discv5.Bucket.RISCV64 (Placement view)
open Discv5.SendPacket.RISCV64
open Discv5.Action.RISCV64 (bufferLoan capacity used available)
open Discv5.RISCV64.LinuxRAM

set_option maxRecDepth 16000
set_option maxHeartbeats 2500000

open Discv5.Baseline (Region)
open Discv5.SendPacket (Send endpointOffset endpointBytes lengthOffset dataOffset)

def queueRecord (s : CPU) : Region :=
  ⟨queuePointer s + BitVec.ofNat 64 (Action.bufferHeader + queueUsed s), 120⟩

def queueCount (s : CPU) : Region := ⟨queuePointer s + 16#64, 8⟩

def QueuePublished (p : Placement) (s : CPU) (r : Send) (t : RegisterMachine) : Prop :=
  mappedBytes (view p t) (queueCount s).base 8 = BitVec.ofNat 64 r.reservation.usedAfter ∧
  (∀ i < endpointOffset, (view p t).byteAt ((queueRecord s).base + BitVec.ofNat 64 i) = r.reservation.byte i) ∧
  (∀ i : Fin 32, (view p t).byteAt ((queueRecord s).base + BitVec.ofNat 64 endpointOffset + BitVec.ofNat 64 i.val) =
    endpointBytes r.destination r.padding i) ∧
  mappedBytes (view p t) ((queueRecord s).base + BitVec.ofNat 64 lengthOffset) 8 = BitVec.ofNat 64 r.packet.size ∧
  (∀ i < r.packet.size, (view p t).byteAt ((queueRecord s).base + BitVec.ofNat 64 dataOffset + BitVec.ofNat 64 i) =
    r.packet[i]!.toBitVec) ∧
  (∀ i, dataOffset + r.packet.size ≤ i → i < (queueRecord s).size →
    (view p t).byteAt ((queueRecord s).base + BitVec.ofNat 64 i) = 0#8)

def QueueResult (p : Placement) (s : CPU) (actual : Nat) (challenge : Challenge)
    (final : RegisterMachine) : Prop :=
  match reference actual (queueUsed s) challenge with
  | none => ∀ a, (queueRegion s actual).Contains a → (view p final).byteAt a = s.mem.read8 a
  | some r => QueuePublished p s r final ∧
      ∀ a, (queueRegion s actual).Contains a → ¬(queueRecord s).Contains a →
        ¬(queueCount s).Contains a → (view p final).byteAt a = s.mem.read8 a

/-- Eliminate the nested call state from the postcondition, including the
    physical alias test on the untouched portion of the caller's queue. -/
theorem queue_result {p : Placement} {child final : RegisterMachine}
    {actual : Nat} {base : Addr} {s : CPU} {challenge : Challenge}
    (entry : Entry p actual child base)
    (inputs : Inputs p child challenge.destination challenge.padding challenge.wireBytes)
    (q : QueueStateAtCall s actual p child) (result : ReturnedQueue p child final challenge) :
    QueueResult p s actual challenge final := by
  have count : countRegion p child = queueCount s := by
    rw [countRegion, Discv5.Action.RISCV64.countField, q.pointer]
    rfl
  have record : outputRegion p child = queueRecord s := by
    rw [outputRegion, Discv5.Action.RISCV64.output, q.pointer, q.count,
      ← inputs.packetLength, action_size]
    rfl
  have inside (a : Addr) (h : (queueRegion s actual).Contains a) :
      (bufferLoan p child).Contains a := q.region.symm ▸ h
  unfold ReturnedQueue at result
  rw [q.extent, q.count] at result
  unfold QueueResult
  by_cases enough : 120 ≤ actual - Action.bufferHeader - queueUsed s
  · rw [reference_fits _ _ _ enough] at result ⊢
    have fits : Fits p child := by
      rw [Fits, ← inputs.packetLength, action_size, available, q.extent, q.count]
      exact enough
    rcases result with ⟨writes, rest⟩
    unfold Published at writes
    rw [count, record] at writes
    refine ⟨writes, ?_⟩
    intro a hit outsideRecord outsideCount
    refine (rest _ (inside a hit) ?_).trans (q.unchanged a hit)
    rintro ⟨b, part, phys⟩
    have same := entry.platform.writeDistinct b a (.inr (action_in_buffer entry fits part))
      (.inr (inside a hit)) phys
    rw [record, count, same] at part
    exact part.elim outsideRecord outsideCount
  · rw [reference_short _ _ _ (Nat.lt_of_not_ge enough)] at result ⊢
    exact fun a hit => (result a (inside a hit)).trans (q.unchanged a hit)

end Discv5.SendWhoareyou.RISCV64
