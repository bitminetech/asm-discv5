import ImportedProofs.Discv5PacketEncode.Admission

namespace Discv5.PacketEncode
open EthLibPacket.Networking.Discv5 EthLibPacket.Cryptography
open EthLibPacket.Cryptography.Aes

set_option maxHeartbeats 800000

open Crypto.Baseline (Region Address)

namespace Layout

def recordDest (l : Layout) : Address := l.head + 722#64

/-- The two descriptor words precede the record payload. The target follows
    the 39-byte clear prefix and 131 fixed bytes of handshake authentication. -/
structure RecordLoan (l : Layout) (i : Input) (dst src count : Word64) : Prop where
  destination : dst = l.recordDest
  source : src = l.recordData
  size : count.toNat = i.record.size
  aligned : src.toNat % 8 = 0
  srcValid : Region.Valid ⟨src,count.toNat⟩
  dstValid : Region.Valid ⟨dst,count.toNat⟩
  srcInside : ∀ a, Region.Contains ⟨src,count.toNat⟩ a → l.record.Contains a ∧
    l.header.Contains a ∧ ¬l.output.Contains a
  dstInside : ∀ a, Region.Contains ⟨dst,count.toNat⟩ a → l.output.Contains a ∧ l.header.Contains a
  separate : Region.Disjoint ⟨src,count.toNat⟩ ⟨dst,count.toNat⟩

variable {l : Layout} {i : Input}

theorem Valid.record_loan (v : Valid l i) (use : l.recordUsed i) :
    l.RecordLoan i l.recordDest (l.head + BitVec.ofNat 64 l.recordOffset + 200#64) l.recordCount := by
  obtain ⟨address,start,aligned,last⟩ := v.record_address use
  have len := v.recordSize use
  have capacity := use.2
  have low := (v.record_bounds use).1
  have room : l.head.toNat + 1064 ≤ 2^64 := v.header.1
  have dest : l.recordDest.toNat = l.head.toNat + 722 := by
    rw [recordDest,BitVec.toNat_add,show (722#64).toNat = 722 by rfl]
    omega
  rw [address]
  refine ⟨rfl,rfl,len.symm,aligned,?_,?_,?_,?_,?_⟩
  all_goals
    simp only [Region.Valid,Region.Disjoint,Region.Contains,record,Layout.header,output,
      BitVec.toNat_add,show (200#64).toNat = 200 by rfl,show (528#64).toNat = 528 by rfl]
    intros
    omega

theorem Valid.descriptor (v : Valid l i) {n : Nat} (field : n = 208 ∨ n = 216) :
    let addr := l.head + BitVec.ofNat 64 n
    addr.toNat % 8 = 0 ∧ ∀ k : Nat, k < 8 →
      let a := addr + BitVec.ofNat 64 k
      a.toNat = l.head.toNat + n + k ∧ l.record.Contains a ∧
        l.header.Contains a ∧ ¬l.output.Contains a := by
  have room : l.head.toNat + 1064 ≤ 2^64 := v.header.1
  have align : l.head.toNat % 8 = 0 := v.header.2
  simp only [Region.Contains,record,Layout.header,output,BitVec.toNat_add,BitVec.toNat_ofNat,
    show (200#64).toNat = 200 by rfl,show (528#64).toNat = 528 by rfl]
  constructor
  · omega
  · intro k hk
    omega

theorem Valid.record_suffix (v : Valid l i) (use : l.recordUsed i) :
    ∃ a, authdata i = .ok a ∧ (clear i a).size = 170 + i.record.size ∧
      (clear i a).data.toList.drop 170 = i.record.data.toList := by
  let a := Authdata.handshake i.source ⟨i.signature.toArray⟩ ⟨i.ephemeralKey.toArray⟩ i.record
  have bound : i.record.size ≤ 300 := by rw [v.recordSize use]; exact use.2
  have auth : authdata i = .ok a := by simp [authdata,a,use.1,bound]
  refine ⟨a,auth,?_,?_⟩
  · rw [clear_length auth]
    change 39 + (131 + i.record.size) = _
    omega
  · let fixed := i.iv.toList ++ [100, 105, 115, 99, 118, 53, 0, 1, UInt8.ofNat i.flag.toNat] ++
      i.nonce.toList ++ (EthLibPacket.Base.ByteOrder.toBE 2 (authLength a)).toList ++
      i.source.toList ++ [64, 33] ++ i.signature.toList ++ i.ephemeralKey.toList
    have bytes : (clear i a).data.toList = fixed ++ i.record.data.toList := by
      simp [clear,headerBytes,authBytes,a,fixed,List.append_assoc]
    have size : fixed.length = 170 := by simp [fixed]
    rw [bytes,← size,List.drop_left]

end Layout

end Discv5.PacketEncode
