import ImportedProofs.Discv5PacketEncode.Memory

namespace Discv5.PacketEncode
open EthLibPacket.Networking.Discv5 EthLibPacket.Cryptography
open EthLibPacket.Cryptography.Aes

set_option maxHeartbeats 800000

open Crypto.Baseline (Address Region)

/-- Fixed-length copies from the input portion of the header. Protocol
    literals, the optional record and AES output use separate sources. -/
inductive Field where
  | clearIV | nonce | sender | signature | ephemeral | idNonce | wireIV
  deriving DecidableEq

namespace Field

def offset : Field → Nat
  | .clearIV | .wireIV => 0
  | .nonce => 16
  | .sender => 40
  | .signature => 96
  | .ephemeral => 160
  | .idNonce => 72

def size : Field → Nat
  | .clearIV | .wireIV | .idNonce => 16
  | .nonce => 12
  | .sender => 32
  | .signature => 64
  | .ephemeral => 33

def outputOffset : Field → Nat
  | .clearIV => 552
  | .nonce => 577
  | .sender | .idNonce => 591
  | .signature => 625
  | .ephemeral => 689
  | .wireIV => 24

def bytes (i : Input) : Field → List UInt8
  | .clearIV | .wireIV => i.iv.toList
  | .nonce => i.nonce.toList
  | .sender => i.source.toList
  | .signature => i.signature.toList
  | .ephemeral => i.ephemeralKey.toList
  | .idNonce => i.identityNonce.toList

def active (l : Layout) (i : Input) : Field → Prop
  | .sender => i.flag = 0 ∨ i.flag = 2
  | .signature | .ephemeral => l.recordUsed i
  | .idNonce => i.flag = 1
  | _ => True

def src (l : Layout) (f : Field) := l.head + BitVec.ofNat 64 f.offset
def dst (l : Layout) (f : Field) :=
  (if f = .wireIV then l.packet.base else l.head) + BitVec.ofNat 64 f.outputOffset

def count (f : Field) := BitVec.ofNat 64 f.size

theorem length (f : Field) (i : Input) : (f.bytes i).length = f.size := by
  cases f <;> simp [size,bytes]

theorem exact_count (f : Field) : f.count.toNat = f.size := by cases f <;> rfl

theorem bounds (f : Field) :
    f.offset + f.size ≤ 200 ∧
    (f = .wireIV ∨ (552 ≤ f.outputOffset ∧ f.outputOffset + f.size ≤ 722)) := by
  cases f <;> decide

variable {m n : Arm64.Memory} {l : Layout} {i : Input} {f : Field}

theorem input (data : InputBytes m l i) (use : f.active l i) :
    Bytes m (f.src l) (f.bytes i) := by
  cases f with
  | clearIV | wireIV => simpa [src,offset,bytes] using data.iv
  | nonce => exact data.nonce
  | sender => exact data.source use
  | signature => exact data.signature use
  | ephemeral => exact data.ephemeralKey use
  | idNonce => exact data.identityNonce use

structure Loan (l : Layout) (f : Field) : Prop where
  srcValid : Region.Valid ⟨f.src l,f.size⟩
  dstValid : Region.Valid ⟨f.dst l,f.size⟩
  srcInside : ∀ a, Region.Contains ⟨f.src l,f.size⟩ a → l.header.Contains a ∧ ¬l.output.Contains a
  dstInside : ∀ a, Region.Contains ⟨f.dst l,f.size⟩ a →
    if f = .wireIV then l.packet.Contains a else l.output.Contains a ∧ l.header.Contains a
  separate : Region.Disjoint ⟨f.src l,f.size⟩ ⟨f.dst l,f.size⟩

theorem loan (v : l.Valid i) (room : 40 ≤ l.packet.bytes) (f : Field) : Loan l f := by
  have header : l.head.toNat + 1064 ≤ 2^64 := v.header.1
  have packet := v.packet.1
  unfold Region.Valid at packet
  have away := v.statePrivate l.packet (by simp)
  obtain ⟨read,write⟩ := f.bounds
  have source : (f.src l).toNat = l.head.toNat + f.offset := by
    rw [src,BitVec.toNat_add,BitVec.toNat_ofNat]
    omega
  by_cases wire : f = .wireIV
  · subst f
    have target : (wireIV.dst l).toNat = l.packet.base.toNat + 24 := by
      change (l.packet.base + 24#64).toNat = _
      rw [BitVec.toNat_add,show (24#64).toNat = 24 by rfl]
      omega
    have small : wireIV.size = 16 := rfl
    have zero : wireIV.offset = 0 := rfl
    refine ⟨?_,?_,?_,?_,?_⟩
    all_goals
      simp only [Region.Valid,Region.Contains,Region.Disjoint,Layout.header,Layout.output,
        source,target,small,if_true,BitVec.toNat_add,show (528#64).toNat = 528 by rfl]
      try omega
    intro a hit
    apply away a
    simp only [Layout.header,Region.Contains]
    omega
  · have slot := write.resolve_left wire
    have target : (f.dst l).toNat = l.head.toNat + f.outputOffset := by
      rw [dst,if_neg wire,BitVec.toNat_add,BitVec.toNat_ofNat]
      omega
    refine ⟨?_,?_,?_,?_,?_⟩
    all_goals
      simp only [Region.Valid,Region.Contains,Region.Disjoint,Layout.header,Layout.output,
        source,target,if_neg wire,BitVec.toNat_add,show (528#64).toNat = 528 by rfl]
      intros
      omega

theorem accepted_loan {h total : Nat} (v : l.Valid i) (ok : l.Correct i (.write h total))
    (f : Field) : Loan l f := by
  obtain ⟨a,prepared,_,length,_,room,_⟩ := ok
  have facts := buffer_sizes v prepared
  have wire := facts.wireLen
  have clearSize := facts.clearLen
  apply loan v _ f
  omega

theorem written (data : InputBytes m l i) (use : f.active l i)
    (copied : ∀ j < f.count.toNat, n.read8 (f.dst l + BitVec.ofNat 64 j) =
      m.read8 (f.src l + BitVec.ofNat 64 j)) :
    Bytes n (f.dst l) (f.bytes i) := by
  rw [exact_count,← length f i] at copied
  exact (input data use).transfer copied

end Field

end Discv5.PacketEncode
