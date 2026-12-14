import ImportedProofs.Discv5ENRDecode.X86LittleEndian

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

def slotView (m : Mem) : Portable.SlotView := fun p ko kl vo vl kind =>
  readOctets m (p + BitVec.ofNat 64 0) 4 = littleEndian 4 ko.toNat ∧
  readOctets m (p + BitVec.ofNat 64 4) 4 = littleEndian 4 kl.toNat ∧
  readOctets m (p + BitVec.ofNat 64 8) 4 = littleEndian 4 vo.toNat ∧
  readOctets m (p + BitVec.ofNat 64 12) 4 = littleEndian 4 vl.toNat ∧
  readOctets m (p + BitVec.ofNat 64 16) 4 = littleEndian 4 kind.toNat

theorem skip_field (m : Mem) (p v : Val) (j k : Nat)
    (js : j + 4 ≤ 24) (ks : k + 4 ≤ 24) (apart : k + 4 ≤ j ∨ j + 4 ≤ k) :
    readOctets (putField m p (BitVec.ofNat 64 j) v) (p + BitVec.ofNat 64 k) 4 =
      readOctets m (p + BitVec.ofNat 64 k) 4 :=
  ((putField_only _ _ _ _).subrange (by omega : j + 4 ≤ 3208) (by omega : k + 4 ≤ 3208) apart).octets

theorem slot_written (m : Mem) (p a b c d kind : Val) :
    slotView (valueFields (putField (putField (putField m p 0 a) p 4 b) p 16 kind) p c d)
      p (a.truncate 32) (b.truncate 32) (c.truncate 32) (d.truncate 32) (kind.truncate 32) := by
  unfold slotView valueFields
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · exact (skip_field _ _ _ 12 0 (by decide) (by decide) (by decide)).trans <|
    (skip_field _ _ _ 8 0 (by decide) (by decide) (by decide)).trans <|
    (skip_field _ _ _ 16 0 (by decide) (by decide) (by decide)).trans <|
    (skip_field _ _ _ 4 0 (by decide) (by decide) (by decide)).trans <|
    field_octets _ _ _ _
  · exact (skip_field _ _ _ 12 4 (by decide) (by decide) (by decide)).trans <|
    (skip_field _ _ _ 8 4 (by decide) (by decide) (by decide)).trans <|
    (skip_field _ _ _ 16 4 (by decide) (by decide) (by decide)).trans <|
    field_octets _ _ _ _
  · exact (skip_field _ _ _ 12 8 (by decide) (by decide) (by decide)).trans <|
    field_octets _ _ _ _
  · exact field_octets _ _ _ _
  · exact (skip_field _ _ _ 12 16 (by decide) (by decide) (by decide)).trans <|
    (skip_field _ _ _ 8 16 (by decide) (by decide) (by decide)).trans <|
    field_octets _ _ _ _

theorem pair_written (s : Cpu) (m : Mem) (n : Nat) (key value : Record) :
    pairRowWords (slotView (pairMemory s m n key value)) (pairPtr s n) key value := by
  have slot (vo vl kind : Val) := slot_written m (pairPtr s n) (BitVec.ofNat 64 key.offset)
    (BitVec.ofNat 64 key.length) vo vl kind
  unfold pairRowWords rowValueFields pairMemory headFields keyFields rowKind
  by_cases hk : value.kind = .bytes
  · simpa only [hk, if_true, truncateWord] using slot (BitVec.ofNat 64 value.offset) (BitVec.ofNat 64 value.length) 1
  · let len := BitVec.ofNat 64 value.length
    let head := BitVec.ofNat 64 (headerBytes len)
    simpa only [hk, if_false, truncateWord, listFields, Portable.listHeaderSize, headerBytes, len, head] using
      slot (BitVec.ofNat 64 value.offset - head) (len + head) 2

end Discv5.ENRDecode.X86_64
