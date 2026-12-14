import ImportedProofs.Discv5ENRDecode.X86Blank

namespace Discv5.ENRDecode.X86_64

open X86
open Crypto.Baseline (Authority)
open Crypto.ChaCha20.X86_64 (execute)
open Crypto.HMACSHA256.X86_64 (savedBase savedOffset)
open Crypto.Poly1305.X86_64 (CodeAuthority DataPermitted DataGrants)
open Crypto.X86_64 (savedReg)
open Crypto.X86_64.FieldReplay (loaded)
open Crypto.X86_64.Linked (LinkedReplay)
open Crypto.P256.PointLoad.X86_64 (parentTrace)
open Discv5.Imported.Secp256k1LiftX.X86_64 (returnPC Returned)

open Rlp.Reference (Record recordAt)
open Portable (wireRowBytes)
open EthLib.Networking.Enr (KEY_ID KEY_IP KEY_IP6 KEY_UDP KEY_UDP6)

variable {base : Val} {layout : LinkLayout} {s t u : Cpu} {a : Authority} {off : Nat}
  {wire : ByteArray} {rows : Array Record}

set_option maxRecDepth 14000
set_option maxHeartbeats 3000000



variable {i n extent : Nat} {v : Cpu} {key value : Record}

open Rlp.Reference (WellFormed)

variable {prev : Option Record} {flags : Val}

open Discv5.Bucket.X86_64 (offset_in read_written_byte read_write_word)
open Discv5.Copy.X86_64 (readBytes)
open Portable (PairOutputRows pairRowWords SpanWords rowValueFields truncateWord)
open EthLib.Networking.Enr (Enr)
open EthLib.Serialization.Rlp (Item)

variable {m m' last : Mem} {j k width : Nat} {ptr : Val} {pairs : List (ByteArray × Item)}

variable {base : Val} {layout : LinkLayout} {a : Authority} {mask : Val}

theorem span_octets (p : Val) (span : PairSpan)
    (slot : slotView m p (BitVec.ofNat 32 span.keyOffset) (BitVec.ofNat 32 span.keyLength)
      (BitVec.ofNat 32 span.valueOffset) (BitVec.ofNat 32 span.valueLength) (BitVec.ofNat 32 span.valueKind))
    (reserved : readOctets m (p + BitVec.ofNat 64 20) 4 = List.replicate 4 0) :
    readOctets m p 24 = span.publish := by
  obtain ⟨ko, kl, vo, vl, tag⟩ := slot
  simp only [four_le, BitVec.add_zero] at ko kl vo vl tag
  change readOctets m p (4 + 4 + 4 + 4 + 4 + 4) = _
  rw [readOctets_append, readOctets_append, readOctets_append, readOctets_append, readOctets_append]
  change readOctets m p 4 ++ readOctets m (p + BitVec.ofNat 64 4) 4 ++
    readOctets m (p + BitVec.ofNat 64 8) 4 ++ readOctets m (p + BitVec.ofNat 64 12) 4 ++
    readOctets m (p + BitVec.ofNat 64 16) 4 ++ readOctets m (p + BitVec.ofNat 64 20) 4 = _
  rw [ko, kl, vo, vl, tag, reserved]
  have zero : littleEndian 4 0 = List.replicate 4 0 := by decide +kernel
  simp only [PairSpan.publish, List.flatMap_cons, List.flatMap_nil, List.append_nil, List.append_assoc, zero]

theorem spans_octets (spans : List PairSpan)
    (slots : ∀ i (hi : i < spans.length),
      readOctets m (pairPtr s (n + i)) 24 = spans[i].publish) :
    readOctets m (pairPtr s n) (24 * spans.length) = spans.flatMap PairSpan.publish := by
  induction spans generalizing n with
  | nil => rfl
  | cons span rest ih =>
    have top : readOctets m (pairPtr s n) 24 = span.publish := slots 0 (by simp)
    have next : pairPtr s n + BitVec.ofNat 64 24 = pairPtr s (n+1) := by
      rw [pairPtr, pairPtr, BitVec.add_assoc, ← BitVec.ofNat_add]
      congr 2
    rw [List.length_cons, show 24 * (rest.length + 1) = 24 + 24 * rest.length by omega,
      readOctets_append, next, top, List.flatMap_cons, ih]
    intro i hi
    rw [show n + 1 + i = n + (i + 1) by omega]
    exact slots (i + 1) (by simp [hi])

end Discv5.ENRDecode.X86_64
