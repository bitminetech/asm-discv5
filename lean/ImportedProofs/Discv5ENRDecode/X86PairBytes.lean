import ImportedProofs.Discv5ENRDecode.X86SlotBytes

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

theorem AuthPublication.pair_bytes
    (done : AuthPublication s t u (checkedRecord record point bytes))
    (res : ScanResult s t off wire rows m record point)
    (h : CountRights base layout a s wire) (o : OutputRights s a off wire) (empty : Blank s m)
    (small : wire.size ≤ 300) (parsed : Discv5.RLPDecode.reference .enr wire = .ok rows)
    (shape : Portable.acceptedPrefix wire rows) :
    ∃ spans, recordSpans record = .ok spans ∧ spans.length = record.pairs.length ∧
      readOctets u.mem (outputBase s + 136#64) 3072 =
        spans.flatMap PairSpan.publish ++ List.replicate (24 * (128 - spans.length)) 0 := by
  have wf := (Discv5.RLPDecode.canonical_table parsed).1
  obtain ⟨spans, encoded, count, words⟩ :=
    (done.slots res h o wf).lockedSpans small parsed shape res.required.decoded
  refine ⟨spans, encoded, count, ?_⟩
  have lim := res.required.count
  have table := spans_octets (m := u.mem) (s := s) (n := 0) spans (by
    intro i hi
    rw [Nat.zero_add]
    exact span_octets _ _ (words i hi) (done.reserved res h o empty (by omega)))
  rw [show 3072 = 24 * spans.length + 24 * (128 - spans.length) by omega, readOctets_append]
  apply congrArg₂ List.append table
  rw [BitVec.add_assoc, show 136#64 = BitVec.ofNat 64 136 from rfl, ← BitVec.ofNat_add]
  apply done.zeros res h o empty (by omega) (by omega)
  intro j hj
  right
  unfold pairOffset
  omega

end Discv5.ENRDecode.X86_64
