import ImportedProofs.Discv5OnHandshake.VerifyAreas

namespace Discv5.OnHandshake
open Arm64 (Memory)
open Crypto.Baseline (Region)
open SendMessage (Layout Within offset_within offset_aligned offsets_apart disjoint_flip)
open SendMessage.Layout (atOffset)
open OnMessagePacket (PacketData challengeSlot)
open PacketEncode.Layout (WellLocated)
open AES128GHASH.RV64 (octets)

variable {l : Layout} {d : SendMessage.Input} {i : Input} {j n : Nat} {src : Source} {m : Memory}

structure VerifyData (l : Layout) (i : Input) (j : Nat) (src : Source) (m : Memory) : Prop where
  key : octets m (staticKey l src) 33 = (src.key i).toList
  challenge : octets m (keyBuffers l j).challenge 63 = (i.challenge j).toList
  header : octets m (decodedHeader l).base 1064 = i.decoded.toList
  destination : octets m l.sourceId.base 32 = i.recipient.toList

def VerifyRead (l : Layout) (j : Nat) (src : Source) (a : Word) :=
  (staticRegion l src).Contains a ∨ (keyBuffers l j).salt.Contains a ∨
    (decodedHeader l).Contains a ∨ l.sourceId.Contains a

theorem VerifyAreas.read (areas : VerifyAreas l j src) {a : Word}
    (h : VerifyRead l j src a) : PacketData l a := by
  rcases h with x|x|x|x
  · exact areas.key.2 _ x
  · exact .inr (.inr (areas.challenge.2 _ x))
  · exact .inl (areas.header.2 _ x)
  · exact .inr (.inr (areas.destination.2 _ x))

theorem VerifyAreas.apart (areas : VerifyAreas l j src) (v : l.Valid d)
    {a : Word} (w : (verdict l).Contains a) (h : VerifyRead l j src a) : False := by
  rcases h with x|x|x|x
  · exact areas.resultKey a ⟨w,x⟩
  · exact v.stateScratch a ⟨areas.challenge.2 _ x,areas.result.2 _ w⟩
  · exact areas.resultHeader a ⟨w,x⟩
  · exact v.stateScratch a ⟨areas.destination.2 _ x,areas.result.2 _ w⟩

theorem VerifyData.transfer {t : Memory} (data : VerifyData l i j src m)
    (areas : VerifyAreas l j src) (same : ∀ a, VerifyRead l j src a → t.read8 a = m.read8 a) :
    VerifyData l i j src t :=
  ⟨(kept_octets areas.key.1 (fun a h => same a (.inl h))).trans data.key,
    (kept_octets areas.challenge.1 (fun a h => same a (.inr (.inl h)))).trans data.challenge,
    (kept_octets areas.header.1 (fun a h => same a (.inr (.inr (.inl h))))).trans data.header,
    (kept_octets areas.destination.1 (fun a h => same a (.inr (.inr (.inr h))))).trans data.destination⟩

theorem VerifyData.advance {t : Memory} (data : VerifyData l i j src m)
    (areas : VerifyAreas l j src) (step : OnMessagePacket.Intact l m t) : VerifyData l i j src t :=
  data.transfer areas (fun a h => step a (areas.read h))

set_option maxRecDepth 16000 in
theorem supplied_key {r : ENRDecode.CheckedRecord} (size : r.publicKey.size = 33)
    (pub : OnAddNode.Published (field m (publication l).base) r) :
    octets m (staticKey l (.supplied (OnAddNode.routed i.record r size))) 33 =
      (Source.key i (.supplied (OnAddNode.routed i.record r size))).toList := by
  have pos : l.scratch.base + 2296 = (publication l).base + 32#64 := by
    change _ = l.scratch.base + 2264#64 + 32#64
    rw [BitVec.add_assoc]; rfl
  rw [staticKey,pos]
  apply List.ext_getElem
  · simp [octets]
  intro b hb hn
  have len : b < 33 := by simpa using hn
  simp only [octets,List.getElem_map,List.getElem_range,BitVec.add_assoc]
  have key := pub.key b (by rw [Array.length_toList]; change b < r.publicKey.size; omega)
  rw [Array.getElem_toList] at key
  unfold field at key
  rw [BitVec.ofNat_add] at key
  exact congrArg UInt8.ofBitVec key

theorem from_octets {x : IDVerify.Input} (data : VerifyData l i j src m)
    (key : x.publicKey.toList = octets m (staticKey l src) 33)
    (challenge : x.challenge.toList = octets m (keyBuffers l j).challenge 63)
    (header : x.header.toList = octets m (decodedHeader l).base 1064)
    (dest : x.destination.toList = octets m l.sourceId.base 32) :
    x = identity i j src := by
  have k := key.trans data.key
  have c := challenge.trans data.challenge
  have h := header.trans data.header
  have r := dest.trans data.destination
  cases x
  simp only [identity,IDVerify.Input.mk.injEq]
  exact ⟨Vector.toList_inj.mp k,Vector.toList_inj.mp c,Vector.toList_inj.mp h,Vector.toList_inj.mp r⟩

end Discv5.OnHandshake
