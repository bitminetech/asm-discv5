import ImportedProofs.Discv5OnNodes.Loans

namespace Discv5.OnNodes
open RequestDispatch
open EthLib.Serialization.Rlp (Item)
open Reference.MsgField (subtreeRecords childrenRecords recordAddress EncodedTail)
open SendMessage (Word Layout)
open OnPong (Query describe shape first field number origin location counts Decoded SameId Agrees Matches)

set_option maxRecDepth 24000
set_option maxHeartbeats 2800000


open CandidateInsert (Candidate)
open ShellSockaddr (UDPEndpoint)
open NodesRecord (candidate visible endpointBytes)
open ENREndpoint (Endpoint nativePort)
open Action (littleByte)

def Usable (c : Candidate) : Prop :=
  ∃ (ep : UDPEndpoint) (padding : Fin 32 → UInt8),
    ep.wellFormed ∧ c.peer.publicKeyAndEndpoint.drop 40 =
      List.ofFn (SendPacket.endpointBytes ep padding)

def fromWords (lo hi : Word) (i : Nat) :=
  UInt8.ofBitVec (if i < 8 then littleByte lo i else littleByte hi (i-8))

theorem native_port (u : UInt16) : nativePort u = u.toBitVec.zeroExtend 64 := by
  apply BitVec.eq_of_toNat_eq
  rw [nativePort,BitVec.toNat_ofNat,BitVec.toNat_setWidth]
  rfl

theorem encoded_byte (port family lo hi : Word) (j : Nat) (hk : j < 32) :
    (endpointBytes ⟨port,family,lo,hi⟩)[j]'(by exact hk) =
      (if j < 8 then littleByte port j else if j < 16 then littleByte family (j-8)
       else (fromWords lo hi (j-16)).toBitVec) := by
  have word (w : Word) : ((List.range 8).map (littleByte w)).length = 8 := by simp
  change (((List.range 8).map (littleByte port)) ++
      ((List.range 8).map (littleByte family)) ++
      ((List.range 8).map (littleByte lo)) ++ ((List.range 8).map (littleByte hi)))[j]'(by simp;omega) =
    (if j < 8 then littleByte port j
     else if j < 16 then littleByte family (j-8)
     else (fromWords lo hi (j-16)).toBitVec)
  by_cases head : j < 8
  · rw [if_pos head,List.getElem_append_left (by simp;omega),List.getElem_append_left (by simp;omega),
      List.getElem_append_left (by simp;omega),List.getElem_map,List.getElem_range]
  rw [if_neg head]
  by_cases tag : j < 16
  · rw [if_pos tag,List.getElem_append_left (by simp;omega),List.getElem_append_left (by simp;omega),
      List.getElem_append_right (by simp;omega),List.getElem_map,List.getElem_range,word]
  rw [if_neg tag]
  rw [fromWords]
  by_cases half : j < 24
  · rw [List.getElem_append_left (by simp;omega),List.getElem_append_right (by simp;omega),
      List.getElem_map,List.getElem_range,if_pos (by omega)]
    simp
  · rw [List.getElem_append_right (by simp;omega),List.getElem_map,List.getElem_range,if_neg (by omega)]
    simp [Nat.sub_sub]

theorem address_words (port : UInt16) (family lo hi : Word)
    (kind : family = 4 ∨ family = 6) :
    ∃ (ep : UDPEndpoint) (pad : Fin 32 → UInt8), ep.wellFormed ∧
      endpointBytes ⟨nativePort port,family,lo,hi⟩ = List.ofFn (SendPacket.endpointBytes ep pad) := by
  have widened : port.toBitVec.zeroExtend 64 = 0#48 ++ port.toBitVec :=
    BitVec.setWidth_eq_append (x := port.toBitVec) (w := 64) (by decide)
  rw [native_port]
  rcases kind with rfl | rfl
  · let ip : Vector UInt8 4 := Vector.ofFn (fun i => fromWords lo hi i.val)
    refine ⟨.ipv4 ⟨ip,none,some port,none⟩ port,fun k => fromWords lo hi (k.val-16),rfl,?_⟩
    apply List.ext_getElem
    · rw [List.length_ofFn]; rfl
    intro j hj hk
    rw [List.length_ofFn] at hk
    refine (encoded_byte (port.toBitVec.zeroExtend 64) 4 lo hi j hk).trans ?_
    rw [List.getElem_ofFn, widened]
    change _ = (if j < 8 then littleByte (0#48 ++ port.toBitVec) j
       else if j < 16 then littleByte 4 (j-8)
       else if j < 16 + 4 then ip.toArray[j-16]!.toBitVec else (fromWords lo hi (j-16)).toBitVec)
    split
    · rfl
    split
    · rfl
    split
    · rw [getElem!_pos ip.toArray (j-16) (by simp;omega)]
      simp [ip]
    · rfl
  · let ip : Vector UInt8 16 := Vector.ofFn (fun i => fromWords lo hi i.val)
    refine ⟨.ipv6 ⟨ip,none,some port,none⟩ port,fun _ => 0,rfl,?_⟩
    apply List.ext_getElem
    · rw [List.length_ofFn]; rfl
    intro j hj hk
    rw [List.length_ofFn] at hk
    refine (encoded_byte (port.toBitVec.zeroExtend 64) 6 lo hi j hk).trans ?_
    rw [List.getElem_ofFn, widened]
    change _ = (if j < 8 then littleByte (0#48 ++ port.toBitVec) j
       else if j < 16 then littleByte 6 (j-8)
       else if j < 16 + 16 then ip.toArray[j-16]!.toBitVec else 0#8)
    split
    · rfl
    split
    · rfl
    rw [getElem!_pos ip.toArray (j-16) (by simp;omega)]
    simp [ip]

end Discv5.OnNodes
