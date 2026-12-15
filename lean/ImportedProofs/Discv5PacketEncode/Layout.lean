import ImportedProofs.Discv5PacketEncode.Outcome
import Proofs.Baseline

namespace Discv5.PacketEncode
open EthLibPacket.Networking.Discv5 EthLibPacket.Cryptography
open EthLibPacket.Cryptography.Aes

set_option maxHeartbeats 800000

open Crypto.Baseline (Region Address)
open Crypto.Reference (ByteList)

structure Layout where
  head : Address
  dest : Address
  key : Address
  message : Region
  packet : Region
  messageOffset : Nat
  recordOffset : Nat
  recordCount : Word64

namespace Layout

def header (l : Layout) : Region := ⟨l.head,1064⟩
def destination (l : Layout) : Region := ⟨l.dest,32⟩
def secret (l : Layout) : Region := ⟨l.key,16⟩
def record (l : Layout) : Region := ⟨l.head+200#64,324⟩
def output (l : Layout) : Region := ⟨l.head+528#64,536⟩
def recordData (l : Layout) := l.record.base + BitVec.ofNat 64 l.recordOffset

def messageList (l : Layout) (i : Input) : ByteList :=
  ⟨l.message.bytes,l.messageOffset,i.message⟩

def recordList (l : Layout) (i : Input) : ByteList :=
  ⟨324,l.recordOffset,i.record⟩

/-- No record bytes or offsets are required when the flag skips the record
    or its count already forces rejection. The outer header extent still
    makes the count word readable. -/
def recordUsed (l : Layout) (i : Input) : Prop :=
  i.flag = 2 ∧ l.recordCount.toNat ≤ 300

def WellLocated (r : Region) : Prop := r.Valid ∧ r.base.toNat % 8 = 0

structure Valid (l : Layout) (i : Input) : Prop where
  header : WellLocated l.header
  destination : WellLocated l.destination
  secret : WellLocated l.secret
  message : WellLocated l.message
  packet : WellLocated l.packet
  messageFits : l.message.bytes < 2^64
  messageLayout : (l.messageList i).WellFormed
  packetRoom : 8 ≤ l.packet.bytes
  packetFits : l.packet.bytes < 2^64
  capacity : i.capacity = l.packet.bytes
  recordLayout : l.recordUsed i → (l.recordList i).WellFormed
  recordSize : l.recordUsed i → i.record.size = l.recordCount.toNat
  unused : ¬l.recordUsed i → i.record = .empty
  statePrivate : ∀ r ∈ [l.message,l.destination,l.secret,l.packet], l.header.Disjoint r
  packetPrivate : ∀ r ∈ [l.message,l.destination,l.secret], l.packet.Disjoint r

variable {l : Layout} {i : Input}

theorem combined {a b : Region} (left : a.Valid) (right : b.Valid)
    (apart : a.Disjoint b) : a.bytes + b.bytes ≤ 2^64 := by
  have h₁ := apart a.base
  have h₂ := apart b.base
  unfold Region.Valid at left right
  unfold Region.Contains at h₁ h₂
  omega

theorem Valid.fits (v : Valid l i) : i.sizes.Fits := by
  have bound := combined v.header.1 v.message.1 (v.statePrivate l.message (by simp))
  change 1064 + l.message.bytes ≤ 2^64 at bound
  have layout := v.messageLayout
  unfold messageList ByteList.WellFormed at layout
  dsimp only at layout
  refine ⟨?_,show i.message.size + 486 < 2^64 by omega, show i.capacity < 2^64 by rw [v.capacity]; exact v.packetFits⟩
  change i.record.size < 2^64
  by_cases used : l.recordUsed i
  · rw [v.recordSize used]
    exact l.recordCount.isLt
  · rw [v.unused used]
    decide

theorem Valid.record_bounds (v : Valid l i) (used : l.recordUsed i) :
    24 ≤ l.recordOffset ∧ l.recordOffset % 8 = 0 ∧ l.recordOffset + i.record.size ≤ 324 := by
  have layout := v.recordLayout used
  unfold recordList ByteList.WellFormed at layout
  dsimp only at layout
  exact ⟨layout.1,layout.2.1,by omega⟩

theorem Valid.record_address (v : Valid l i) (used : l.recordUsed i) :
    (l.head + BitVec.ofNat 64 l.recordOffset + 200#64) = l.recordData ∧
    l.recordData.toNat = l.head.toNat + 200 + l.recordOffset ∧
    l.recordData.toNat % 8 = 0 ∧ l.recordData.toNat + i.record.size ≤ l.head.toNat + 524 := by
  have bound := v.record_bounds used
  have align : l.head.toNat % 8 = 0 := v.header.2
  have room : l.head.toNat + 1064 ≤ 2^64 := v.header.1
  unfold recordData record
  dsimp only
  refine ⟨by rw [BitVec.add_assoc,BitVec.add_comm _ 200#64,← BitVec.add_assoc],?_⟩
  rw [BitVec.toNat_add,BitVec.toNat_add,show (200#64).toNat = 200 by rfl,BitVec.toNat_ofNat]
  omega

end Layout

end Discv5.PacketEncode
