import ImportedProofs.Discv5PacketEncode.Layout

namespace Discv5.PacketEncode
open EthLibPacket.Networking.Discv5 EthLibPacket.Cryptography
open EthLibPacket.Cryptography.Aes

set_option maxHeartbeats 800000

open Crypto.Baseline (Region Address)
open Crypto.Reference (ByteList)

namespace Layout

/-- The oversized count is rejected before any part of that payload is read.
    In particular there is no allocation or record decoding on this path. -/
def expected (l : Layout) (i : Input) : Except Error Output :=
  if i.flag = 2 ∧ 300 < l.recordCount.toNat then .error .invalidPacket else reference i

def statusChoice (l : Layout) (i : Input) : Choice :=
  nativeCheck i.flag.toBitVec l.recordCount (BitVec.ofNat 64 i.message.size)
    (BitVec.ofNat 64 l.packet.bytes)

def Correct (l : Layout) (i : Input) : Choice → Prop
  | .invalid => l.expected i = .error .invalidPacket
  | .short => l.expected i = .error .bufferTooSmall ∧
      ∃ a, authdata i = .ok a ∧ totalLength i a ≤ 1280 ∧ i.capacity < 24 + totalLength i a
  | .write clearLen total =>
    ∃ a, prepare i = .ok a ∧ clearLen = (clear i a).size ∧ total = (resultBytes i a).size ∧
      l.expected i = .ok ⟨clear i a,resultBytes i a⟩ ∧
      24 + total ≤ l.packet.bytes ∧ total ≤ 1280 ∧ (i.flag = 2 → l.recordUsed i)

variable {l : Layout} {i : Input}

theorem Valid.check (v : Valid l i) : Correct l i (l.statusChoice i) := by
  by_cases bad : i.flag = 2 ∧ 300 < l.recordCount.toNat
  · have tooBig : ¬l.recordCount ≤ 300#64 := by rw [BitVec.le_def]; exact Nat.not_le.mpr bad.2
    have wrong : l.statusChoice i = .invalid := by
      simp [statusChoice,nativeCheck,bad.1,tooBig]
    rw [wrong]
    exact if_pos bad
  have referenceEq : l.expected i = reference i := if_neg bad
  have same : l.statusChoice i = inputChoice i := by
    rw [statusChoice,inputChoice,v.capacity]
    by_cases hs : i.flag = 2
    · have use : l.recordUsed i := ⟨hs, Nat.le_of_not_lt (fun h => bad ⟨hs,h⟩)⟩
      rw [v.recordSize use,BitVec.ofNat_toNat]
      rfl
    · have ne : i.flag.toBitVec ≠ 2#64 := fun eq => hs (UInt64.toBitVec_inj.mp eq)
      simp only [nativeCheck,ne,false_and,if_false]
  rw [same]
  have valid := post i v.fits
  cases choice : inputChoice i <;> rw [choice] at valid
  · exact referenceEq.trans valid
  · exact ⟨referenceEq.trans valid.1,valid.2⟩
  · obtain ⟨a,ok,header,total,result,room,limit⟩ := valid
    rw [v.capacity] at room
    exact ⟨a,ok,header,total,referenceEq.trans result,room,limit,
      fun flag => ⟨flag,Nat.le_of_not_lt (fun h => bad ⟨flag,h⟩)⟩⟩

theorem Valid.sufficient (v : Valid l i) (room : 1304 ≤ l.packet.bytes) :
    (l.statusChoice i).status ≠ 1 := by
  have h := v.check
  cases eq : l.statusChoice i <;> rw [eq] at h
  · decide
  · obtain ⟨_,_,_,limit,small⟩ := h
    rw [v.capacity] at small
    omega
  · exact (by decide : 0#64 ≠ 1#64)

theorem Valid.record_access (v : Valid l i) (used : l.recordUsed i)
    (k : Nat) (fit : k < i.record.size) :
    let a := l.recordData + BitVec.ofNat 64 k
    a.toNat = l.head.toNat + 200 + l.recordOffset + k ∧ l.record.Contains a ∧
      l.header.Contains a ∧ ¬l.output.Contains a := by
  obtain ⟨_,start,_,stop⟩ := v.record_address used
  have bound := v.record_bounds used
  have room : l.head.toNat + 1064 ≤ 2^64 := v.header.1
  have addr : (l.recordData + BitVec.ofNat 64 k).toNat = l.head.toNat + 200 + l.recordOffset + k := by
    rw [BitVec.toNat_add,BitVec.toNat_ofNat]
    omega
  refine ⟨addr,?_⟩
  simp only [Region.Contains,record,Layout.header,output,addr,BitVec.toNat_add,
    show (200#64).toNat = 200 by rfl,show (528#64).toNat = 528 by rfl]
  omega

end Layout

end Discv5.PacketEncode
