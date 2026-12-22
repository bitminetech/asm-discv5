import ImportedProofs.Discv5OnMessagePacket.Borrow
import ImportedProofs.Discv5HandleMessage.Directory

namespace Discv5.OnMessagePacket
open Arm64 (Memory)
open OnPing (Request sender)
open SendMessage (Layout)
open SendPacket (endpointBytes)

set_option maxHeartbeats 1400000

private theorem field_word (m : Memory) (a value : Word)
    (data : ∀ j : Fin 8, m.read8 (a + BitVec.ofNat 64 j.val) = Action.littleByte value j.val) :
    m.read64 a = value := by
  apply BitVec.eq_of_getLsbD_eq
  intro b hb
  let k : Fin 8 := ⟨b/8,by omega⟩
  have h := congrArg (fun z : Byte => z.getLsbD (b%8)) ((word_byte m a k).trans (data k))
  simp only [Action.littleByte,BitVec.getLsbD_extractLsb',Nat.mod_lt b (by decide : 0 < 8),
    decide_true,Bool.true_and,k] at h
  simpa only [Nat.div_add_mod] using h

private theorem endpoint_words (r : Request) (padding : Fin 32 → UInt8) (j : Fin 8) :
    endpointBytes r.source padding ⟨j.val,by omega⟩ = Action.littleByte r.portWord j.val ∧
    endpointBytes r.source padding ⟨8+j.val,by omega⟩ = Action.littleByte r.family j.val := by
  rcases r with ⟨id,seq,⟨dest,upper⟩⟩
  cases dest <;> obtain ⟨j,h⟩ := j <;> interval_cases j <;> exact ⟨rfl,rfl⟩

private theorem endpoint_ip (r : Request) (padding : Fin 32 → UInt8)
    (k : Nat) (h : k < r.address.length) (fit : 16+k < 32) :
    endpointBytes r.source padding ⟨16+k,fit⟩ = r.address[k] := by
  rcases r with ⟨id,seq,⟨dest,upper⟩⟩
  cases dest with
  | ipv4 e p =>
    have enough : k < e.ip.toArray.size := by
      simpa only [Request.address,List.length_map,Array.length_toList] using h
    have len : k < 4 := by simpa using enough
    change (if 16+k < 8 then Action.littleByte (BitVec.append upper p.toBitVec) (16+k)
      else if 16+k < 16 then Action.littleByte 4 (16+k-8)
      else if 16+k < 16+4 then e.ip.toArray[16+k-16]!.toBitVec
      else (padding ⟨16+k,fit⟩).toBitVec) = _
    rw [if_neg (by omega),if_neg (by omega),if_pos (by omega),Nat.add_sub_cancel_left,
      getElem!_pos e.ip.toArray k enough]
    simp only [Request.address,List.getElem_map,Array.getElem_toList]
  | ipv6 e p =>
    have enough : k < e.ip.toArray.size := by
      simpa only [Request.address,List.length_map,Array.length_toList] using h
    have len : k < 16 := by simpa using enough
    change (if 16+k < 8 then Action.littleByte (BitVec.append upper p.toBitVec) (16+k)
      else if 16+k < 16 then Action.littleByte 6 (16+k-8)
      else if 16+k < 16+16 then e.ip.toArray[16+k-16]!.toBitVec
      else (padding ⟨16+k,fit⟩).toBitVec) = _
    rw [if_neg (by omega),if_neg (by omega),if_pos (by omega),Nat.add_sub_cancel_left,
      getElem!_pos e.ip.toArray k enough]
    simp only [Request.address,List.getElem_map,Array.getElem_toList]

theorem sender_source {m : Memory} {l : Layout} {d : SendMessage.Input}
    (reply : l.origin = .reply) (queue : SendMessage.Queue m l d) (id : ByteArray) :
    OnPing.Source m l (HandleMessage.pingInput l m d id) := by
  let r := HandleMessage.pingInput l m d id
  have ep : ∀ k : Fin 32, m.read8 (sender l + BitVec.ofNat 64 k.val) =
      endpointBytes r.source d.padding k := by
    have h := queue.endpoint
    rw [Layout.endpoint,reply] at h
    exact h
  refine ⟨rfl,field_word _ _ _ ?_,field_word _ _ _ ?_,?_⟩
  · intro j
    exact (ep ⟨j.val,by omega⟩).trans (endpoint_words r d.padding j).1
  · intro j
    rw [BitVec.add_assoc,← BitVec.ofNat_add]
    exact (ep ⟨8+j.val,by omega⟩).trans (endpoint_words r d.padding j).2
  · apply List.ext_getElem (Copy.ARM64.readBytes_length _ _ _)
    intro k _ hk
    have lim : r.address.length ≤ 16 := by
      rw [OnPing.address_length]
      split <;> decide
    have fit : 16+k < 32 := by change k < r.address.length at hk; omega
    rw [Reply.read_index _ _ _ _ hk,BitVec.add_assoc,← BitVec.ofNat_add]
    exact (ep ⟨16+k,fit⟩).trans (endpoint_ip r d.padding k hk fit)

end Discv5.OnMessagePacket
