import ImportedProofs.Discv5PacketEncode.Sizes

namespace Discv5.PacketEncode
open EthLibPacket.Networking.Discv5 EthLibPacket.Cryptography
open EthLibPacket.Cryptography.Aes

set_option maxHeartbeats 800000

variable {i : Input} {a : Authdata}

def clear (i : Input) (a : Authdata) : ByteArray :=
  ⟨(i.iv.toList ++ headerBytes i a).toArray⟩

def wire (i : Input) (a : Authdata) (payload : ByteArray) : ByteArray :=
  ⟨(i.iv.toList ++ mask i.destination i.iv (headerBytes i a) ++ payload.data.toList).toArray⟩

theorem header_length (checked : authdata i = .ok a) :
    (headerBytes i a).length = 23 + authLength a := by
  obtain ⟨bytes,len,_⟩ := auth_agrees checked
  rw [bytes] at len
  simp [headerBytes,len]
  omega

theorem clear_length (checked : authdata i = .ok a) :
    (clear i a).size = 39 + authLength a := by
  unfold clear
  rw [ByteArray.size,List.size_toArray,List.length_append,Vector.length_toList,header_length checked]
  omega

theorem wire_length (checked : authdata i = .ok a) (payload : ByteArray)
    (length : payload.size = sealedLength i a) :
    (wire i a payload).size = totalLength i a := by
  unfold wire totalLength
  rw [ByteArray.size,List.size_toArray,List.length_append, List.length_append,Vector.length_toList,
      mask_length,header_length checked,Array.length_toList]
  change 16 + (23 + authLength a) + payload.size = _
  omega

theorem encoding (checked : authdata i = .ok a) (bounded : totalLength i a ≤ 1280)
    {payload : ByteArray} (length : payload.size = sealedLength i a) :
    (⟨i.iv, ⟨i.nonce,a⟩,payload⟩ : Packet).encode i.destination = .ok (wire i a payload) := by
  have cap : ¬ MAX_PACKET_SIZE < (wire i a payload).size := by
    rw [wire_length checked _ length]
    exact Nat.not_lt.mpr bounded
  unfold Packet.encode
  simp only [header_agrees checked]
  unfold wire at cap ⊢
  simp only [bind,Except.bind,if_neg cap,pure,Except.pure]

theorem prepared (success : prepare i = .ok a) :
    authdata i = .ok a ∧ totalLength i a ≤ 1280 ∧ 24 + totalLength i a ≤ i.capacity := by
  unfold prepare at success
  cases ha : authdata i with
  | error err => rw [ha] at success; contradiction
  | ok auth =>
    rw [ha] at success
    by_cases limit : 1280 < totalLength i auth
    · simp [limit,bind,Except.bind] at success
    by_cases small : i.capacity < 24 + totalLength i auth
    · simp [limit,small,bind,Except.bind,pure,Except.pure] at success
    simp [limit,small,bind,Except.bind,pure,Except.pure] at success
    subst auth
    exact ⟨rfl,Nat.le_of_not_lt limit,Nat.le_of_not_lt small⟩

/-- The four native temporary buffers are independently large enough.
    The sealed output uses at most 1280 payload bytes. -/
theorem staging (success : prepare i = .ok a) :
    24 + (headerBytes i a).length ≤ 520 ∧ 24 + (clear i a).size ≤ 536 ∧
    24 + sealedLength i a ≤ 1304 ∧ 24 + totalLength i a ≤ i.capacity := by
  obtain ⟨checked,limit,capacity⟩ := prepared success
  have le := (auth_agrees checked).2.2.2.2
  rw [header_length checked, clear_length checked]
  unfold totalLength at limit
  omega

end Discv5.PacketEncode
