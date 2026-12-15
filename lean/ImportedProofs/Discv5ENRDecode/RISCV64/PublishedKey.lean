import ImportedProofs.Discv5ENRDecode.RISCV64.SlotRows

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

def outputBytes (s : CPU) (m : Memory) (j len : Nat) :=
  (List.range len).map fun i => UInt8.ofBitVec (m.read8 (fieldPtr s j + BitVec.ofNat 64 i))

theorem Held.bytes (h : Held s m m' j len) :
    outputBytes s m' j len = outputBytes s m j len := by
  apply List.map_congr_left
  intro i hi
  have fit := List.mem_range.mp hi
  rw [field_shift, read8_of_cell _ (h (j + i) (by omega) (by omega))]

theorem Buffers.copied (b : Buffers s input size)
    (fit : j + len ≤ 3208) (length : value.length = len)
    (within : value.offset + value.length ≤ input.bytes.size)
    (bytes : ∀ k, k < input.bytes.size → m.read8 (wireAddr s input k) = input.bytes.data[k]!.toBitVec) :
    outputBytes s (moved m (payloadStart s input value) (fieldPtr s j) len) j len =
      rowBytes input.bytes value := by
  rw [outputBytes, rowBytes, length]
  apply List.map_congr_left
  intro i hi
  have idx := List.mem_range.mp hi
  have valid : (Discv5.Baseline.Region.mk (fieldPtr s j) len).Valid :=
    regionSlice_valid _ j len b.output.valid fit
  rw [moved_byte valid i idx, payloadStart, wire_shift, bytes _ (by omega)]

theorem publishes_iff (wf : WellFormed rows input.bytes) (inside : i < rows.size) (key : Record) (xs : List UInt8) :
    publishPairKey xs (wireRowBytes input.bytes key) (itemAt rows input.bytes i) =
      if action input key (recordAt rows i) = .secp then rowBytes input.bytes (recordAt rows i) else xs := by
  cases kind : (recordAt rows i).kind with
  | list =>
    rw [itemAt.eq_def, dif_pos inside]
    dsimp only
    simp [kind, action, publishPairKey]
  | bytes =>
    have fields := (wf.record _ inside).2.2
    rw [kind] at fields
    have fit : (recordAt rows i).offset + (recordAt rows i).length ≤ input.bytes.size := fields.2
    rw [wireRowBytes_item inside kind, publishPairKey, bytes_len fit, row_bytes fit]
    by_cases secp : wireRowBytes input.bytes key = keySecp256k1
    · rw [action_secp kind secp]
      by_cases len : (recordAt rows i).length = 33 <;> simp [secp, len]
    · by_cases id : wireRowBytes input.bytes key = KEY_ID
      · rw [action_id kind fit id]
        simp only [secp, false_and, ↓reduceIte]
        split <;> simp
      · rw [if_neg (fun h => secp h.1), if_neg (action_other id secp _).2.2]


def publishedKey (s : CPU) (m : Memory) := outputBytes s m 32 33

theorem Iteration.published (w : Iteration s input rows i n (savedLength s m (recordAt rows i)) last)
    (b : Buffers s input size) (wf : WellFormed rows input.bytes)
    (present : i+1 < rows.size) (room : n < 128) :
    publishedKey s last = publishPairKey (publishedKey s m)
      (rowPair input.bytes rows i).1 (rowPair input.bytes rows i).2 := by
  have keep : Held s m (publishMem s (savedLength s m (recordAt rows i)) rows i n) 32 33 :=
    (b.hold_local (by decide) 112 (by decide) m _).trans
      (b.hold_pair (by decide) room (.inl (by omega)) _ _ _)
  unfold rowPair
  dsimp only
  rw [publishes_iff wf present, w.mem, pairAction]
  have valid := action_valid input (recordAt rows i) (recordAt rows (i+1))
  split
  next yes =>
    rw [yes] at valid ⊢
    have kind := valid.1
    have fields := (wf.record _ present).2.2
    rw [kind] at fields
    exact b.copied (j := 32) (len := 33) (by decide) valid.2 fields.2 w.wire
  next no =>
    exact (keep.trans (b.hold_optional (by decide) (.inl (by decide)) _ valid no)).bytes

theorem Emitted.published (run : Emitted s input rows i n m last pairs)
    (b : Buffers s input size) (wf : WellFormed rows input.bytes) :
    publishedKey s last = recordPublishedKey (publishedKey s m) pairs := by
  induction run with
  | done => rfl
  | step _ present _ room _ writes _ ih =>
    rw [ih, writes.published b wf present room]; rfl

end Discv5.ENRDecode.RISCV64
