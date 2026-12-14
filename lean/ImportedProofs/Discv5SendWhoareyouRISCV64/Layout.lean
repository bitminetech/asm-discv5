import ImportedProofs.Discv5SendWhoareyouRISCV64.Headers
import ImportedProofs.Discv5SendWhoareyouRISCV64.CopyStage
import ImportedProofs.Discv5SendWhoareyouReference

namespace Discv5.SendWhoareyou.RISCV64

open Crypto.RISCV64
open Discv5.Baseline (Region)

def scratch (s : CPU) : Region := ⟨s.reg 10#5, 65536⟩
def challengeSlot (s : CPU) : Region := ⟨s.reg 11#5, 136⟩
def privateStack (s : CPU) : Region := ⟨s.reg 2#5 - 1600#64, 1600⟩
def headerListRegion (s : CPU) : Region := ⟨s.reg 10#5 + 11016#64, 72⟩
def maskListRegion (s : CPU) : Region := ⟨s.reg 10#5 + 11096#64, 72⟩
def packetListRegion (s : CPU) : Region := ⟨s.reg 10#5 + 6776#64, 1304⟩

def slice (r : Region) (offset bytes : Nat) : Region :=
  ⟨r.base + BitVec.ofNat 64 offset, bytes⟩

theorem slice_base {r : Region} (valid : r.Valid) {offset bytes : Nat}
    (within : offset + bytes ≤ r.size) (positive : 0 < bytes) :
    (slice r offset bytes).base.toNat = r.base.toNat + offset := by
  change r.base.toNat + r.size ≤ 2^64 at valid
  change (r.base + BitVec.ofNat 64 offset).toNat = _
  rw [BitVec.toNat_add, BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt (show offset < 2^64 by omega),
    Nat.mod_eq_of_lt (show r.base.toNat + offset < 2^64 by omega)]

theorem slice_within {r : Region} (valid : r.Valid) {offset bytes : Nat}
    (within : offset + bytes ≤ r.size) (positive : 0 < bytes) :
    (slice r offset bytes).Valid ∧ ∀ p, (slice r offset bytes).Contains p → r.Contains p := by
  have base := slice_base valid within positive
  change r.base.toNat + r.size ≤ 2^64 at valid
  constructor
  · change (slice r offset bytes).base.toNat + bytes ≤ 2^64
    rw [base]
    omega
  · intro p h
    change (slice r offset bytes).base.toNat ≤ p.toNat ∧
      p.toNat < (slice r offset bytes).base.toNat + bytes at h
    rw [base] at h
    change r.base.toNat ≤ p.toNat ∧ p.toNat < r.base.toNat + r.size
    omega

theorem scratch_loans (s : CPU) (valid : (scratch s).Valid) :
    (headerListRegion s).Valid ∧ (maskListRegion s).Valid ∧ (packetListRegion s).Valid ∧
    (headerListRegion s).Disjoint (maskListRegion s) ∧
    (packetListRegion s).Disjoint (headerListRegion s) ∧
    (packetListRegion s).Disjoint (maskListRegion s) := by
  have header := slice_within valid (offset := 11016) (bytes := 72) (by simp [scratch]) (by decide)
  have mask := slice_within valid (offset := 11096) (bytes := 72) (by simp [scratch]) (by decide)
  have packet := slice_within valid (offset := 6776) (bytes := 1304) (by simp [scratch]) (by decide)
  have apart {a b x y : Nat} (left : a + x ≤ (scratch s).size) (right : b + y ≤ (scratch s).size)
      (xpos : 0 < x) (ypos : 0 < y) (sep : a + x ≤ b) :
      (slice (scratch s) a x).Disjoint (slice (scratch s) b y) := by
    intro p aHit bHit
    have aHead := slice_base valid left xpos
    have bHead := slice_base valid right ypos
    change _ ≤ p.toNat ∧ p.toNat < (slice (scratch s) a x).base.toNat + x at aHit
    change (slice (scratch s) b y).base.toNat ≤ p.toNat ∧ _ at bHit
    rw [aHead] at aHit
    rw [bHead] at bHit
    omega
  exact ⟨header.1, mask.1, packet.1,
    apart (by simp [scratch]) (by simp [scratch]) (by decide) (by decide) (by decide),
    apart (by simp [scratch]) (by simp [scratch]) (by decide) (by decide) (by decide),
    apart (by simp [scratch]) (by simp [scratch]) (by decide) (by decide) (by decide)⟩

open EthLibPacket.Networking.Discv5 (maskingKey)
open Crypto.ChaCha20 (atByte)

structure ChallengeLoan (s : CPU) (challenge : Challenge) : Prop where
  region : (challengeSlot s).Valid
  key : ∀ i : Fin 16, s.mem.read8 (atByte (s.reg 11#5) i.val) = (maskingKey challenge.peer)[i].toBitVec
  endpoint : ∀ i : Fin 32, s.mem.read8 (atByte (s.reg 11#5 + 32#64) i.val) =
    Discv5.SendPacket.endpointBytes challenge.destination challenge.padding i
  target : challenge.destination.wellFormed
  iv : ∀ i : Fin 16, s.mem.read8 (atByte (s.reg 11#5 + 72#64) i.val) = challenge.iv[i].toBitVec
  header : ∀ (i : Nat) (hi : i < challenge.headerBytes.toArray.size),
    s.mem.read8 (atByte (s.reg 11#5 + 88#64) i) = challenge.headerBytes.toArray[i].toBitVec

inductive CopySegment
  | header | iv | masked

def CopySegment.callee : CopySegment → Callee
  | .header => .copyHeader
  | .iv => .copyIV
  | .masked => .copyMasked

def CopySegment.bytes : CopySegment → Nat
  | .header | .masked => 47
  | .iv => 16

def CopySegment.source (s : CPU) (segment : CopySegment) : Region :=
  match segment with
  | .header => slice (challengeSlot s) 88 segment.bytes
  | .iv => slice (challengeSlot s) 72 segment.bytes
  | .masked => slice (scratch s) 11120 segment.bytes

def CopySegment.target (s : CPU) (segment : CopySegment) : Region :=
  match segment with
  | .header => slice (scratch s) 11040 segment.bytes
  | .iv => slice (scratch s) 6800 segment.bytes
  | .masked => slice (scratch s) 6816 segment.bytes

theorem CopySegment.geometry (segment : CopySegment) {s : CPU}
    (ctx : (scratch s).Valid) (record : (challengeSlot s).Valid)
    (apart : (challengeSlot s).Disjoint (scratch s)) :
    (segment.source s).Valid ∧ (segment.target s).Valid ∧
      (segment.source s).Disjoint (segment.target s) ∧
      (∀ p, (segment.source s).Contains p → (challengeSlot s).Contains p ∨ (scratch s).Contains p) ∧
      (∀ p, (segment.target s).Contains p → (scratch s).Contains p) := by
  cases segment with
  | header =>
    have src := slice_within record (offset := 88) (bytes := 47) (by simp [challengeSlot]) (by decide)
    have dst := slice_within ctx (offset := 11040) (bytes := 47) (by simp [scratch]) (by decide)
    exact ⟨src.1, dst.1, fun p h => apart p (src.2 p h) ∘ dst.2 p,
      fun p h => .inl (src.2 p h), dst.2⟩
  | iv =>
    have src := slice_within record (offset := 72) (bytes := 16) (by simp [challengeSlot]) (by decide)
    have dst := slice_within ctx (offset := 6800) (bytes := 16) (by simp [scratch]) (by decide)
    exact ⟨src.1, dst.1, fun p h => apart p (src.2 p h) ∘ dst.2 p,
      fun p h => .inl (src.2 p h), dst.2⟩
  | masked =>
    have src := slice_within ctx (offset := 11120) (bytes := 47) (by simp [scratch]) (by decide)
    have dst := slice_within ctx (offset := 6816) (bytes := 47) (by simp [scratch]) (by decide)
    refine ⟨src.1, dst.1, ?_, fun p h => .inr (src.2 p h), dst.2⟩
    intro p a b
    have low := a.1
    have high := b.2
    change (slice (scratch s) 11120 47).base.toNat ≤ p.toNat at low
    change p.toNat < (slice (scratch s) 6816 47).base.toNat + 47 at high
    rw [slice_base ctx (by simp [scratch]) (by decide)] at low high
    omega

end Discv5.SendWhoareyou.RISCV64
