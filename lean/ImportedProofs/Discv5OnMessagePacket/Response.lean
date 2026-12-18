import ImportedProofs.Discv5OnMessagePacket.Authentication

namespace Discv5.OnMessagePacket

open EthLibPacket.Networking.Discv5 (Packet)
open SendWhoareyou (Challenge)
variable {i : Input} {j : Nat}

theorem fresh_packet (i : Input) :
    (fresh i).packet = ChallengeNew.packet (mint i) := rfl

theorem slot_packet (c : Challenge) :
    ChallengeNew.packetBytes c.packet = .ok (c.slotData.map UInt8.toBitVec) := by
  rw [ChallengeNew.packetBytes,Packet.messageAd,SendWhoareyou.header_agrees]
  change Except.ok ((c.iv.toList ++ c.headerBytes).toArray.toList.map UInt8.toBitVec) = _
  rw [List.toList_toArray]
  rfl

theorem fresh_clear (i : Input) :
    (fresh i).slotData.map UInt8.toBitVec = (ChallengeNew.reference (mint i)).clear := by
  have eq := slot_packet (fresh i)
  rw [fresh_packet,ChallengeNew.packet_agrees] at eq
  exact (Except.ok.inj eq).symm

theorem fresh_wire (i : Input) :
    (ChallengeNew.packet (mint i)).encode i.sender = .ok (fresh i).wireBytes :=
  SendWhoareyou.wire_agrees (fresh i)

theorem fresh_fields (i : Input) :
    (ChallengeNew.reference (mint i)).sender = (fun k => ((fresh i).peer.get k).toBitVec) ∧
    (ChallengeNew.reference (mint i)).endpoint =
      SendPacket.endpointBytes (fresh i).destination (fresh i).padding ∧
    (ChallengeNew.reference (mint i)).sent = i.now + 1 ∧
    (ChallengeNew.reference (mint i)).randomCounter = i.counter + 2 := by
  exact ⟨rfl,rfl,rfl,rfl⟩

def enqueue (i : Input) (c : Challenge) : Option SendPacket.Send :=
  if 120 ≤ i.capacity - Action.bufferHeader - i.used then
    some ⟨⟨Action.bufferHeader + i.used,120,i.used + 120,SendPacket.kind⟩,
      c.destination,c.padding,c.wireBytes⟩
  else none

theorem enqueue_eq (i : Input) (c : Challenge) :
    SendWhoareyou.reference i.capacity i.used c = enqueue i c := by
  unfold enqueue
  split
  · exact SendWhoareyou.reference_fits _ _ _ (by assumption)
  · exact SendWhoareyou.reference_short _ _ _ (by omega)

theorem reuse_path (hit : (probe i).selected = some j) :
    challenge i = .reuse j ∧ j < 32 ∧
    Reusable (extend i.peer) (extend i.address) i.now (i.slots j) ∧
    effects i (challenge i) =
      (probe i).cleared.map Effect.expire ++ [.respond j (enqueue i (i.pending j))] := by
  have eq : challenge i = .reuse j := by rw [challenge, hit]
  refine ⟨eq,(probe_valid i).bound _ hit,lookup_hit hit,?_⟩
  rw [eq,effects,enqueue_eq]

theorem create_path (miss : (probe i).selected = none) :
    ∃ j, (allocate i).selected = some j ∧ challenge i = .create j ∧ j < 32 ∧
      effects i (challenge i) = (probe i).cleared.map Effect.expire ++
        [.issue j (ChallengeNew.reference (mint i)),.respond j (enqueue i (fresh i))] := by
  obtain ⟨j,hit,limit⟩ := allocation i
  have eq : challenge i = .create j := by rw [challenge,miss]; simp only [hit,Option.getD_some]
  refine ⟨j,hit,eq,limit,?_⟩
  rw [eq,effects,allocation_preserves miss,List.append_nil,enqueue_eq]

end Discv5.OnMessagePacket
