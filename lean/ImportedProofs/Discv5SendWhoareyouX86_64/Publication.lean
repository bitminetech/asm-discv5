import ImportedProofs.Discv5SendWhoareyouX86_64.ThroughLeave

namespace Discv5.SendWhoareyou.X86_64

open X86 Crypto.Baseline Crypto.X86_64
open Crypto.ARM64.Imported (caller_region_contains_offset)
open Discv5.Reseed.X86_64 (read_word_congr)

def publication (initial out : Cpu) (challenge : Challenge) : Prop :=
  let queue := SendNative.queueRegion initial (Discv5.Action.X86_64.capacity initial)
  match reference (Discv5.Action.X86_64.capacity initial) (Discv5.Action.X86_64.used initial) challenge with
  | none => ∀ x, queue.Contains x → out.mem.read x = initial.mem.read x
  | some record =>
    let body := (⟨queue.base + BitVec.ofNat 64 record.reservation.offset, 120⟩ : Region)
    let count := (⟨queue.base + 16#64, 8⟩ : Region)
    out.mem.readSize .q count.base = BitVec.ofNat 64 record.reservation.usedAfter ∧
    (∀ i < Discv5.SendPacket.endpointOffset, out.mem.read (body.base + BitVec.ofNat 64 i) =
      record.reservation.byte i) ∧
    (∀ i : Fin 32, out.mem.read (body.base + BitVec.ofNat 64 (Discv5.SendPacket.endpointOffset + i.val)) =
      Discv5.SendPacket.endpointBytes record.destination record.padding i) ∧
    out.mem.readSize .q (body.base + BitVec.ofNat 64 Discv5.SendPacket.lengthOffset) =
      BitVec.ofNat 64 record.packet.size ∧
    (∀ i < record.packet.size, out.mem.read (body.base + BitVec.ofNat 64 (Discv5.SendPacket.dataOffset + i)) =
      record.packet[i]!.toBitVec) ∧
    (∀ i, Discv5.SendPacket.dataOffset + record.packet.size ≤ i → i < 120 →
      out.mem.read (body.base + BitVec.ofNat 64 i) = 0) ∧
    ∀ x, queue.Contains x → ¬body.Contains x → ¬count.Contains x → out.mem.read x = initial.mem.read x

theorem Entry.send_publication {p : Program} {a : Authority} {actual : Nat} {s current : Cpu}
    {challenge : Challenge} (entry : Entry p a actual s challenge)
    {env : Environment (p.scope s actual)} {tick : Nat}
    (send : ThroughSend p s current (p.scope s actual) env tick challenge)
    (queueInitial : ∀ x, (SendNative.queueRegion s actual).Contains x →
      (called (Fragment.send.run current) p.send).mem.read x = s.mem.read x)
    (final : Cpu) (held : ∀ x, (SendNative.queueRegion s actual).Contains x →
      final.mem.read x = send.send.result.mem.read x) :
    publication s final challenge := by
  let before := called (Fragment.send.run current) p.send
  let out := send.send.result
  have source := send.send.action
  have capacity : Discv5.Action.X86_64.capacity before = Discv5.Action.X86_64.capacity s :=
    congrArg Discv5.Baseline.Region.size send.queue
  have base : Discv5.Action.X86_64.buffer before = Discv5.Action.X86_64.buffer s :=
    congrArg Discv5.Baseline.Region.base send.queue
  have used : Discv5.Action.X86_64.used before = Discv5.Action.X86_64.used s := send.used
  have localOut (x : Val) (hit : (SendNative.queueRegion s actual).Contains x) :
      ¬Discv5.SendPacket.X86_64.LocalWrite before x := by
    intro wrote
    have inside := SendNative.stack_inside send.layout entry.stack x wrote
    exact entry.stackQueue _ ⟨inside, hit⟩
  have lens : Discv5.SendPacket.length (Discv5.SendPacket.X86_64.packetLength before) = 120 := by
    rw [send.layout.length]
    decide
  unfold Discv5.SendPacket.X86_64.Result at source
  change (match Discv5.SendPacket.reference (Discv5.Action.X86_64.capacity before) (Discv5.Action.X86_64.used before)
        challenge.destination challenge.padding challenge.wireBytes with
    | none => _
    | some _ => _) at source
  rw [capacity, used, ← reference_agrees] at source
  unfold publication
  rw [entry.queue.capacity]
  rw [entry.queue.capacity] at source
  have initialFits := entry.queue.fits
  change 24 + Discv5.Action.X86_64.used s ≤ actual at initialFits
  by_cases room : 120 ≤ actual - Discv5.Action.bufferHeader - Discv5.Action.X86_64.used s
  · rw [reference_fits _ _ challenge room] at source ⊢
    let B := Discv5.Action.X86_64.buffer s
    let offset := 24 + Discv5.Action.X86_64.used s
    have fit : offset + 120 ≤ actual := by
      unfold Discv5.Action.bufferHeader at room
      dsimp only [offset]
      omega
    have actionByte (i : Nat) (hi : i < 120) :
        (SendNative.queueRegion s actual).Contains (B + BitVec.ofNat 64 offset + BitVec.ofNat 64 i) := by
      have point := caller_region_contains_offset (SendNative.queueRegion s actual) entry.queue.valid
        (offset + i) (by change offset + i < actual; omega)
      rw [BitVec.ofNat_add, ← BitVec.add_assoc] at point
      exact point
    have recordBase : (Discv5.SendPacket.X86_64.actionBytes before).base = B + BitVec.ofNat 64 offset := by
      change Discv5.Action.X86_64.buffer before +
        BitVec.ofNat 64 (Discv5.Action.bufferHeader + Discv5.Action.X86_64.used before) = _
      rw [base, used]
      rfl
    have countBase : (Discv5.SendPacket.X86_64.usedWord before).base = B + 16#64 := by
      change Discv5.Action.X86_64.buffer before + 16#64 = _
      rw [base]
    obtain ⟨pub, frame⟩ := source
    obtain ⟨count, header, endpoint, size, data, padding⟩ := pub
    have sameCount : final.mem.readSize .q (B + 16#64) = out.mem.readSize .q (B + 16#64) := by
      apply read_word_congr
      intro i hi
      apply held
      have point := caller_region_contains_offset (SendNative.queueRegion s actual) entry.queue.valid
        (16 + i) (by change 16 + i < actual; omega)
      rw [BitVec.ofNat_add, ← BitVec.add_assoc] at point
      exact point
    have sameLength :
        final.mem.readSize .q (B + BitVec.ofNat 64 offset + BitVec.ofNat 64 Discv5.SendPacket.lengthOffset) =
        out.mem.readSize .q (B + BitVec.ofNat 64 offset + BitVec.ofNat 64 Discv5.SendPacket.lengthOffset) := by
      apply read_word_congr
      intro i hi
      rw [BitVec.add_assoc, ← BitVec.ofNat_add]
      exact held _ (actionByte _ (by unfold Discv5.SendPacket.lengthOffset; omega))
    rw [recordBase] at header endpoint size data padding
    rw [countBase] at count
    refine ⟨sameCount.trans count, ?_, ?_, sameLength.trans size, ?_, ?_, ?_⟩
    · intro i hi
      exact (held _ (actionByte i (by unfold Discv5.SendPacket.endpointOffset at hi; omega))).trans (header i hi)
    · intro i
      have bound := i.isLt
      exact (held _ (actionByte _ (by unfold Discv5.SendPacket.endpointOffset; omega))).trans (endpoint i)
    · intro i hi
      have h : i < 63 := by simpa only [wire_size] using hi
      exact (held _ (actionByte _ (by unfold Discv5.SendPacket.dataOffset; omega))).trans (data i hi)
    · intro i low hi
      exact (held _ (actionByte _ hi)).trans (padding i low (by rwa [action_size]))
    · intro x hit action count
      have actionOutside : ¬(Discv5.SendPacket.X86_64.actionBytes before).Contains x := by
        change ¬(⟨(Discv5.SendPacket.X86_64.actionBytes before).base,
          Discv5.SendPacket.length (Discv5.SendPacket.X86_64.packetLength before)⟩ : Region).Contains x
        rw [recordBase, lens]
        exact action
      have countOutside : ¬(Discv5.SendPacket.X86_64.usedWord before).Contains x := by
        change ¬(⟨(Discv5.SendPacket.X86_64.usedWord before).base, 8⟩ : Region).Contains x
        rw [countBase]
        exact count
      exact (held x hit).trans ((frame x (localOut x hit) actionOutside countOutside).trans (queueInitial x hit))
  · have short := reference_short actual (Discv5.Action.X86_64.used s) challenge (Nat.lt_of_not_ge room)
    rw [short] at source ⊢
    dsimp only
    intro x hit
    exact (held x hit).trans ((source x (localOut x hit)).trans (queueInitial x hit))

end Discv5.SendWhoareyou.X86_64
