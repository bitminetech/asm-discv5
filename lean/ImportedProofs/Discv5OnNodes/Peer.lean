import ImportedProofs.Discv5OnNodes.Usable

namespace Discv5.OnNodes
open RequestDispatch
open EthLib.Serialization.Rlp (Item)
open Reference.MsgField (subtreeRecords childrenRecords recordAddress EncodedTail)
open SendMessage (Word Layout)
open OnPong (Query describe shape first field number origin location counts Decoded SameId Agrees Matches)

set_option maxRecDepth 24000
set_option maxHeartbeats 2800000


open CandidateInsert (Candidate)
open Arm64 (Memory)
open Crypto.Baseline (Address)
open NodesRecord (visible peerSlot peers peerCount lookupAt)
open OnAddNode (Reader observeBytes)
open Reference.CandidateFind (slotAddress)
open LookupAdvance (lookupArea candidateArea Identified Peer)

variable {l : Layout} {m : Memory} {r : Reader} {a : Address} {c : Candidate}
  {j : Fin 16} {k : Fin 4}

theorem slot_base (l : Layout) (k : Fin 4) (j : Fin 16) :
    slotAddress (lookupArea l k).base j.val = (candidateArea l k j).base := by
  simp only [slotAddress,Reference.CandidateFind.arrayOffset,Reference.CandidateFind.slotSize,
    lookupArea,candidateArea,SendMessage.Layout.atOffset,Nat.mul_comm j.val,
    Nat.add_assoc,BitVec.ofNat_add,BitVec.add_assoc]

theorem Views.id_at (v : Views r m) (a : Address) : Identified m a (r.node a) := by
  intro k hk
  rw [← v.byte,← r.network a k hk,NodeAdd.idBytes,LookupAdvance.targetByte,Nat.mul_comm]

theorem Views.recipient (v : Views r m) (d : SendMessage.Input)
    (usable : Usable (visible (peerSlot r (lookupArea l k).base j.val))) :
    ∃ peer, Peer l k j (peerSlot r (lookupArea l k).base j.val) peer m := by
  let q := (candidateArea l k j).base
  let tail := observeBytes r.byte (q+32#64) 72
  have width : tail.length = 72 := by simp [tail,observeBytes]
  rw [peerSlot,slot_base] at usable ⊢
  obtain ⟨ep,pad,udp,enc⟩ := usable
  change (tail.take 33 ++ List.replicate 7 0 ++ tail.drop 40).drop 40 = _ at enc
  have len : (tail.take 33 ++ List.replicate 7 (0 : BitVec 8)).length = 40 := by simp [width]
  rw [← len,List.drop_left,len] at enc
  let id : Vector UInt8 32 := Vector.ofFn (fun i => UInt8.ofBitVec (m.read8 (q + num i.val)))
  refine ⟨{d with peer := id, destination := ep, padding := pad},
    v.id_at q,width,?_,⟨?_,?_⟩,udp⟩
  · intro b hb
    change tail[b]? = some (m.read8 (q + 32 + num b))
    simp [tail,observeBytes,v.byte,hb,num]
  · change PacketEncode.Bytes m q id.toList
    intro b hb
    simp [id,num]
  · intro b
    have eq := congrArg (fun ls => ls[b.val]?) enc
    simp only [List.getElem?_drop] at eq
    have fit : b.val < (List.ofFn (SendPacket.endpointBytes ep pad)).length := by rw [List.length_ofFn];exact b.isLt
    rw [List.getElem?_eq_getElem fit,List.getElem_ofFn] at eq
    simp [tail,observeBytes,v.byte,
      show 40+b.val < 72 by omega,BitVec.ofNat_add,← BitVec.add_assoc] at eq
    change m.read8 (q + 72 + num b.val) = SendPacket.endpointBytes ep pad b
    rw [show (72 : Word) = 32#64 + 40#64 by rfl,← BitVec.add_assoc]
    exact eq

end Discv5.OnNodes
