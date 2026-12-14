import ImportedProofs.Discv5ENRDecode.X86EndpointPatch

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

variable {record : Enr} {point : ByteArray} {bytes : List UInt8}

open EthLib.Networking.Enr (keyLt)

variable {prior : EndpointBytes} {slot : EndpointSlot} {item : Item}

theorem input_row
    (input : ∀ j, ∀ hj : j < wire.size,
      m.read (dataBase s off + BitVec.ofNat 64 j) = wire[j].toBitVec)
    (fit : value.offset + value.length ≤ wire.size) :
    readOctets m (keyAddress s off value) value.length = rowBytes wire value := by
  rw [octets_at, rowBytes]
  apply List.map_congr_left
  intro j hj
  have bound := List.mem_range.mp hj
  have inside : value.offset + j < wire.size := by omega
  rw [keyAddress, BitVec.add_assoc, ← BitVec.ofNat_add, input _ inside, getElem!_pos wire.data _ inside]
  rfl

theorem ObservedEndpoints.ipv4 (seen : ObservedEndpoints s m prior)
    (input : ∀ j, ∀ hj : j < wire.size,
      m.read (dataBase s off + BitVec.ofNat 64 j) = wire[j].toBitVec)
    (fit : value.offset + value.length ≤ wire.size) (len : value.length = 4) :
    ObservedEndpoints s (flagWrite s (ipWrite s m off value) 1)
      (prior.withSlot .ipv4 (rowBytes wire value)) := by
  apply seen.patch (slot := .ipv4)
  · intro k w lo hi apart
    have change : ChangesOnly m (ipWrite s m off value) (outputBase s + BitVec.ofNat 64 80) 4 :=
      putField_only _ _ _ _
    exact change.subrange (by decide) (by omega) apart
  · have src := input_row input fit
    rw [len, octets_read _ _ (by decide)] at src
    change readOctets (putField m (outputBase s) 80 _) (outputBase s + 80) 4 = _
    rw [field_octets]
    change littleEndian 4 (BitVec.ofNat 32 (m.readN (keyAddress s off value) 4).toNat).toNat = _
    rw [four_le, src]

theorem ObservedEndpoints.ipv6 (seen : ObservedEndpoints s m prior)
    (input : ∀ j, ∀ hj : j < wire.size,
      m.read (dataBase s off + BitVec.ofNat 64 j) = wire[j].toBitVec)
    (fit : value.offset + value.length ≤ wire.size) (len : value.length = 16) :
    ObservedEndpoints s (flagWrite s (ip6Write s m off value) 4)
      (prior.withSlot .ipv6 (rowBytes wire value)) := by
  apply seen.patch (slot := .ipv6)
  · intro k w lo hi apart
    change k + w ≤ 96 ∨ 96 + 16 ≤ k at apart
    exact (word_range s m 96 _ (by decide) (by omega) (by omega)).trans
      (word_range s _ 104 _ (by decide) (by omega) (by omega))
  · have src := input_row input fit
    rw [len] at src
    change readOctets _ _ (8 + 8) = _ at src ⊢
    rw [← src, readOctets_append, readOctets_append, BitVec.add_assoc, ← BitVec.ofNat_add]
    change readOctets _ (outputBase s + BitVec.ofNat 64 96) 8 ++
      readOctets _ (outputBase s + BitVec.ofNat 64 104) 8 = _
    rw [ip6Write, (word_range s _ 104 _ (by decide) (by decide) (by decide)).octets,
      output_word, output_word, outputRead, outputRead, outputWrite, outputWrite,
      read_write_word, read_write_word, octets_read _ _ (by decide), octets_read _ _ (by decide)]
    rfl

end Discv5.ENRDecode.X86_64
