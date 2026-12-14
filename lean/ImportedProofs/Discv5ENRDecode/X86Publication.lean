import ImportedProofs.Discv5ENRDecode.X86EndpointBytes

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

theorem AuthPublication.publish
    (done : AuthPublication s t u (checkedRecord record point bytes))
    (res : ScanResult s t off wire rows m record point)
    (h : CountRights base layout a s wire) (o : OutputRights s a off wire) (empty : Blank s m)
    (r : ScanState s t a off wire rows)
    (small : wire.size ≤ 300) (parsed : Discv5.RLPDecode.reference .enr wire = .ok rows)
    (shape : Portable.acceptedPrefix wire rows) {capacity : Nat}
    (success : reference capacity wire = .checked (checkedRecord record point bytes)) :
    (checkedRecord record point bytes).publish = .ok (readOctets u.mem (outputBase s) 3208) := by
  obtain ⟨spans, encoded, count, tail⟩ := done.pair_bytes res h o empty small parsed shape
  have seen : ObservedEndpoints s u.mem (checkedEndpointBytes (checkedRecord record point bytes)) := by
    rw [← endpointsAfter_checked success]
    have initial := res.output.endpoints empty.endpoints h o (Discv5.RLPDecode.canonical_table parsed).1
      (checkKeys_pairwise res.required.ordered)
    exact initial.transfer fun _ _ lo hi => done.unchanged (by omega) (by omega) (by omega)
  have head := done.header res h o empty r
  have fields := seen.octets
  have length := done.count_bytes res
  change (checkedRecord record point bytes).publish = .ok (readOctets _ _ (80 + 48 + 8 + 3072))
  rw [readOctets_append, readOctets_append, readOctets_append, head, fields, length]
  change (checkedRecord record point bytes).publish = .ok (_ ++ readOctets u.mem (outputBase s + 136#64) 3072)
  rw [tail, CheckedRecord.publish,
    show recordSpans (checkedRecord record point bytes).record = .ok spans from encoded]
  simp only [bind, Except.bind, pure, Except.pure, endpointBytes, checkedRecord, count, List.append_assoc]

end Discv5.ENRDecode.X86_64
