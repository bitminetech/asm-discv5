import ImportedProofs.Discv5ENRDecode.RISCV64.SavedPointer

namespace Discv5.ENRDecode.RISCV64

open LeanRV64D LeanRV64D.Functions
open Crypto.RISCV64 Crypto.RISCV64.SailPort
open Discv5.Reseed.RISCV64
open Discv5.LogDistance.RISCV64 (Site Encoding)
open Discv5.RISCV64.LinuxRAM (RAMFrame mappedBytes)
open Crypto.AES128CTR.RISCV64 (validAES)

set_option maxRecDepth 65536
set_option maxHeartbeats 5000000


open Rlp.Reference
open Portable (wireRowBytes)
open EthLib.Networking.Enr (Enr KEY_ID KEY_IP KEY_UDP KEY_IP6 KEY_UDP6 keyLt checkKeys flatten)
open EthLib.Serialization.Rlp (Item)
open Crypto.Reference (ByteList)

variable {wire : ByteArray} {rows : Array Record} {i n : Nat} {key value : Record} {s t : CPU}
  {m last : Memory} {flags count : Addr} {prev : Option Record} {result : Bool} {input : ByteList}

open Crypto.HMACSHA256 (regionSlice regionSlice_valid regionSlice_inside)
open Crypto.ARM64.Imported (caller_region_contains_offset caller_outside_delta write64_cells_outside
  read32_of_cells entry_read64_cells read8_of_cell)
open Portable (PairOutputRows pairRowWords)

variable {size j k len width : Nat} {m' m'' : Memory} {pairs : List (ByteArray × Item)}

variable {u v : CPU} {linked : LinkedImage} {record : Enr} {point : ByteArray}

structure ScanResult (s v : CPU) (input : ByteList) (rows : Array Record)
    (initial : Memory) (record : Enr) (point : ByteArray) : Prop where
  required : RequiredRecord input.bytes rows record point
  output : Emitted s input rows 3 0 (scanMemory s input rows (savedSignature s initial)) v.mem record.pairs
  count : v.reg 25#5 = BitVec.ofNat 64 record.pairs.length
  key : publishedKey s v.mem = point.data.toList
  signature : signatureRow s v.mem = rowBase s 1
  number : v.mem.read64 (fieldPtr s 72) = BitVec.ofNat 64 (sequenceNumber input.bytes rows)

theorem Scanned.outputs (scan : Scanned linked s u v input rows)
    (b : Buffers s input size) (parsed : Discv5.RLPDecode.reference .enr input.bytes = .ok rows) :
    ∃ record point, ScanResult s v input rows u.mem record point := by
  obtain ⟨record, point, req, output, count⟩ := scan.emitted parsed
  refine ⟨record, point, req, output, count, ?_, ?_, ?_⟩
  · rw [output.published b (Discv5.RLPDecode.canonical_table parsed).1]
    exact recordPublishedKey_matches record req.ordered req.publicKey req.length _
  · rw [output.row b, scanMemory]
    exact (b.row_word (j := 72) _ _ (by decide)).trans (by rw [signatureRow, savedSignature, read64_write64])
  · have held := output.held (j := 72) (len := 8) b (by decide) (by decide) (by decide) (by decide)
    rw [held.word, scanMemory, fieldPtr, read64_write64]

theorem ScanResult.spans (res : ScanResult s v input rows m record point)
    (b : Buffers s input size) (parsed : Discv5.RLPDecode.reference .enr input.bytes = .ok rows)
    (small : input.bytes.size ≤ 300) (shape : Portable.acceptedPrefix input.bytes rows)
    (keep : ∀ j < 128, Held s v.mem m' (136 + 24*j) 20) :
    ∃ spans, recordSpans record = .ok spans ∧ spans.length = record.pairs.length ∧
      ∀ k (hi : k < spans.length), Portable.SpanWords (slotView m') (s.reg 12) k spans[k] :=
  PairOutputRows.lockedSpans small parsed shape res.required.decoded
    (res.output.slots b (Discv5.RLPDecode.canonical_table parsed).1 keep)

end Discv5.ENRDecode.RISCV64
