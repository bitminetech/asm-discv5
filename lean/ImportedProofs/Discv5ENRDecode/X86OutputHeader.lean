import ImportedProofs.Discv5ENRDecode.X86PairBytes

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

theorem output_word (m : Mem) (s : Cpu) (k : Nat) :
    readOctets m (outputBase s + BitVec.ofNat 64 k) 8 = littleEndian 8 (outputRead s m k).toNat :=
  octets_read _ _ (by decide)

theorem AuthPublication.count_bytes
    (done : AuthPublication s t u (checkedRecord record point bytes))
    (res : ScanResult s t off wire rows m record point) :
    readOctets u.mem (outputBase s + BitVec.ofNat 64 128) 8 = littleEndian 8 record.pairs.length := by
  have count := done.tail.word (j := 96) (by decide)
  rw [compressedPtr, BitVec.add_assoc, ← BitVec.ofNat_add] at count
  rw [output_word, ← res.count]
  unfold outputRead pairCount
  rw [count]
  rw [outputWrite, read_write_word]

theorem AuthPublication.header
    (done : AuthPublication s t u (checkedRecord record point bytes))
    (res : ScanResult s t off wire rows m record point)
    (h : CountRights base layout a s wire) (o : OutputRights s a off wire) (empty : Blank s m)
    (r : ScanState s t a off wire rows) :
    readOctets u.mem (outputBase s) 80 =
      (checkedRecord record point bytes).nodeId.toArray.toList ++ point.data.toList ++
      List.replicate 7 0 ++ littleEndian 8 record.seq.toNat := by
  have node : readOctets u.mem (outputBase s) 32 = (checkedRecord record point bytes).nodeId.toArray.toList := by
    rw [readOctets, copied_octets]
    exact Discv5.IDVerify.X86_64.hash_digest_octets done.node
  have key : readOctets u.mem (outputBase s + BitVec.ofNat 64 32) 33 = point.data.toList :=
    (sameKey (done.unchanged (k := 32) (width := 33) (by decide) (by decide) (by decide))).trans res.key
  have gap := done.zeros (k := 65) (width := 7) res h o empty (by decide) (by decide)
    (by intro j _; left; unfold pairOffset; omega)
  have seq : readOctets u.mem (outputBase s + BitVec.ofNat 64 72) 8 = littleEndian 8 record.seq.toNat := by
    rw [(done.unchanged (by decide) (by decide) (by decide)).octets, output_word,
      res.required.seq, ← r.seq]
    change _ = littleEndian 8 (BitVec.ofNat 64 (outputRead s t.mem 72).toNat).toNat
    simp
  change readOctets _ _ (32 + 33 + 7 + 8) = _
  rw [readOctets_append, readOctets_append, readOctets_append, node, key, gap, seq]

end Discv5.ENRDecode.X86_64
