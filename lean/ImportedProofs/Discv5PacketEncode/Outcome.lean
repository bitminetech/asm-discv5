import ImportedProofs.Discv5PacketEncode.NativeGuard
import ImportedProofs.Discv5PacketEncode.Calls

namespace Discv5.PacketEncode
open EthLibPacket.Networking.Discv5 EthLibPacket.Cryptography
open EthLibPacket.Cryptography.Aes

set_option maxHeartbeats 800000

def inputChoice (i : Input) : Choice :=
  nativeCheck i.flag.toBitVec (BitVec.ofNat 64 i.record.size)
    (BitVec.ofNat 64 i.message.size) (BitVec.ofNat 64 i.capacity)

def Post (i : Input) : Choice → Prop
  | .invalid => reference i = .error .invalidPacket
  | .short => reference i = .error .bufferTooSmall ∧
      ∃ a, authdata i = .ok a ∧ totalLength i a ≤ 1280 ∧ i.capacity < 24 + totalLength i a
  | .write header total =>
    ∃ a, prepare i = .ok a ∧ header = (clear i a).size ∧ total = (resultBytes i a).size ∧
      reference i = .ok ⟨clear i a,resultBytes i a⟩ ∧ 24 + total ≤ i.capacity ∧ total ≤ 1280

theorem short_only {i : Input} (small : prepare i = .error .bufferTooSmall) :
    ∃ a, authdata i = .ok a ∧ totalLength i a ≤ 1280 ∧ i.capacity < 24 + totalLength i a := by
  cases auth : authdata i with
  | error e =>
    unfold authdata at auth
    unfold prepare authdata at small
    split at auth
    · contradiction
    · split at auth
      · contradiction
      · rename_i h k
        split at auth
        · contradiction
        · rename_i z
          simp [h,k,z,Except.bind,bind] at small
  | ok a =>
    refine ⟨a,rfl,?_⟩
    by_cases large : 1280 < totalLength i a
    · simp [prepare,auth,bind,Except.bind,large] at small
    refine ⟨Nat.le_of_not_lt large,?_⟩
    by_cases room : i.capacity < 24 + totalLength i a
    · exact room
    · simp [prepare,auth,bind,Except.bind,large,room,pure,Except.pure] at small

theorem post (i : Input) (fits : i.sizes.Fits) : Post i (inputChoice i) := by
  have h : inputChoice i = i.sizes.choose := native_choice _ fits
  rw [h]
  have valid := choose_agrees i
  cases choice : i.sizes.choose <;> rw [choice] at valid
  · exact failure valid
  · exact ⟨failure valid,short_only valid⟩
  · obtain ⟨a,ready,rfl,rfl⟩ := valid
    obtain ⟨checked,limit,room⟩ := prepared ready
    obtain ⟨result,len,_⟩ := native_reference ready
    exact ⟨a,ready,(clear_length checked).symm,len.symm,result,room,limit⟩

theorem sufficient (i : Input) (fits : i.sizes.Fits) (room : 1304 ≤ i.capacity) :
    (inputChoice i).status ≠ 1 := by
  have h := post i fits
  cases c : inputChoice i <;> rw [c] at h
  · decide
  · obtain ⟨_,_,_,limit,short⟩ := h
    omega
  · exact (by decide : 0#64 ≠ 1#64)

theorem choice_public {i j : Input} (same : i.sizes = j.sizes) :
    inputChoice i = inputChoice j := by
  change nativeCheck i.sizes.flag.toBitVec (BitVec.ofNat 64 i.sizes.record)
    (BitVec.ofNat 64 i.sizes.message) (BitVec.ofNat 64 i.sizes.capacity) = _
  rw [same]
  rfl

end Discv5.PacketEncode
