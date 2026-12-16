import ImportedProofs.Discv5PacketEncode.Updates

namespace Discv5.PacketEncode
open EthLibPacket.Networking.Discv5 EthLibPacket.Cryptography
open EthLibPacket.Cryptography.Aes

set_option maxHeartbeats 800000

set_option maxRecDepth 29000
set_option maxHeartbeats 2000000

open Crypto.Baseline (Address Region)
open Crypto.HMACSHA256 (EncodedByteList)

namespace Frame

def listBias (f : Frame) : Nat := if f.isa = .riscv64 then 112 else 0

theorem list_addresses (f : Frame) :
    f.plain.base = f.workingSP + BitVec.ofNat 64 f.listBias ∧
    f.masked.base = f.workingSP + BitVec.ofNat 64 (f.listBias + 520) ∧
    f.ciphertext.base = f.workingSP + BitVec.ofNat 64 (f.listBias + 1040) ∧
    f.metadata.base = f.workingSP + BitVec.ofNat 64 (f.listBias + 2344) := by
  cases f with
  | mk isa sp =>
    cases isa <;>
      simp only [plain,masked,ciphertext,metadata,slot,low,workingSP,listBias,depth,listStart,privateSize,BitVec.sub_eq_add_neg,
        BitVec.add_assoc] <;> exact ⟨rfl,rfl,rfl,rfl⟩

end Frame

inductive Segment where
  | plain | masked | sealedBody
  deriving DecidableEq

namespace Segment

def data (i : Input) (a : Authdata) : Segment → ByteArray
  | .plain => plainHeader i a
  | .masked => maskedHeader i a
  | .sealedBody => payload i a

def src (l : Layout) (f : Frame) : Segment → Address
  | .plain => l.head + 568#64
  | .masked => f.masked.base + 24#64
  | .sealedBody => f.ciphertext.base + 24#64

def dst (l : Layout) (f : Frame) (i : Input) (a : Authdata) : Segment → Address
  | .plain => f.plain.base + 24#64
  | .masked => l.packet.base + 40#64
  | .sealedBody => l.packet.base + 24#64 + BitVec.ofNat 64 (clear i a).size

def count (i : Input) (a : Authdata) (kind : Segment) :=
  BitVec.ofNat 64 (kind.data i a).size

variable {l : Layout} {f : Frame} {i : Input} {a : Authdata} {m n : Arm64.Memory}

theorem counts (sizes : Buffers l i a) :
    plain.count i a = BitVec.ofNat 64 (clear i a).size - 16#64 ∧
    masked.count i a = BitVec.ofNat 64 (clear i a).size - 16#64 ∧
    ∀ kind : Segment, (kind.count i a).toNat = (kind.data i a).size := by
  have h := sizes.shortBound
  have w := sizes.wireBound
  have len := sizes.clearLen
  have same := sizes.equalLen
  have total := sizes.wireLen
  have eq : BitVec.ofNat 64 (clear i a).size - 16#64 = BitVec.ofNat 64 (plainHeader i a).size := by
    rw [len,Nat.add_comm,BitVec.ofNat_add]
    exact BitVec.add_sub_cancel _ _
  rw [eq]
  refine ⟨rfl,?_,?_⟩
  · simp only [count,data,same]
  · intro kind
    rw [count,BitVec.toNat_ofNat,Nat.mod_eq_of_lt]
    cases kind <;> simp only [data] <;> omega

theorem next (l : Layout) (f : Frame) (sizes : Buffers l i a) :
    masked.dst l f i a + masked.count i a = sealedBody.dst l f i a ∧
    sealedBody.dst l f i a + sealedBody.count i a =
      l.packet.base + 24#64 + BitVec.ofNat 64 (resultBytes i a).size := by
  constructor
  · simp only [dst,count,data,sizes.equalLen,sizes.clearLen,BitVec.ofNat_add]
    rw [← BitVec.add_assoc (l.packet.base + 24#64),BitVec.add_assoc l.packet.base 24#64]
    rfl
  · simp only [dst,count,data,sizes.wireLen,BitVec.ofNat_add,BitVec.add_assoc]

def Source (m : Arm64.Memory) (l : Layout) (f : Frame) (i : Input) (a : Authdata) : Segment → Prop
  | .plain => ClearBytes m l i a
  | .masked => EncodedByteList m f.masked.base (maskList i a)
  | .sealedBody => EncodedByteList m f.ciphertext.base (cipherList i a)

theorem copied {kind : Segment} (sizes : Buffers l i a) (input : kind.Source m l f i a)
    (copy : ∀ j < (kind.count i a).toNat, n.read8 (kind.dst l f i a + BitVec.ofNat 64 j) =
      m.read8 (kind.src l f + BitVec.ofNat 64 j)) :
    Bytes n (kind.dst l f i a) (kind.data i a).data.toList := by
  have bytes : Bytes m (kind.src l f) (kind.data i a).data.toList := by
    cases kind with
    | plain => exact ClearBytes.encoded input |>.2
    | masked => exact Bytes.of_list (v := maskList i a) input
    | sealedBody => exact Bytes.of_list (v := cipherList i a) input
  apply bytes.transfer
  rw [(counts sizes).2.2] at copy
  simpa only [Array.length_toList,ByteArray.size] using copy

end Segment

end Discv5.PacketEncode
