import ImportedProofs.Discv5ENRDecode.RISCV64.EndpointModel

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

variable {prior : EndpointBytes} {slot : EndpointSlot} {item : Item}

theorem output_word (s : CPU) (m : Memory) (j : Nat) :
    outputBytes s m j 8 = littleEndian 8 (m.read64 (fieldPtr s j)).toNat := by
  apply List.map_congr_left
  intro i hi
  have k := List.mem_range.mp hi
  rw [← read64_byte m _ ⟨i, k⟩]
  apply UInt8.toNat_inj.mp
  change (((m.read64 (fieldPtr s j)).toNat >>> (8 * i)) % 2^8) = _ % 2^8
  rw [Nat.shiftRight_eq_div_pow, Nat.pow_mul]

theorem BlankOutput.slice (empty : BlankOutput s m) (fit : j + len ≤ 3208)
    (valid : (outputBuffer s).Valid) : outputBytes s m j len = List.replicate len 0 := by
  have same : outputBytes s m j len = (List.range len).map (fun _ => (0 : UInt8)) := by
    apply List.map_congr_left
    intro i hi
    have h := List.mem_range.mp hi
    rw [field_shift, empty (fieldPtr s (j + i)) (caller_region_contains_offset _ valid (j + i) (by change j + i < 3208; omega))]
    rfl
  rw [same, List.map_const', List.length_range]

structure ObservedEndpoints (s : CPU) (m : Memory) (expected : EndpointBytes) : Prop where
  field : ∀ slot : EndpointSlot, outputBytes s m slot.offset slot.width =
    (expected slot).getD (List.replicate slot.width 0)
  presence : m.read64 (fieldPtr s 120) = expected.mask
  padding : outputBytes s m 84 4 = List.replicate 4 0

theorem ObservedEndpoints.transfer (seen : ObservedEndpoints s m prior) (held : Held s m m' 80 48) :
    ObservedEndpoints s m' prior := by
  refine ⟨?_, (held.sub (by decide) (by decide)).word.trans seen.presence,
    (held.sub (by decide) (by decide)).bytes.trans seen.padding⟩
  intro tag
  have keep : Held s m m' tag.offset tag.width :=
    held.sub (by cases tag <;> decide) (by cases tag <;> decide)
  exact keep.bytes.trans (seen.field tag)

theorem BlankOutput.endpoints (empty : BlankOutput s m) (valid : (outputBuffer s).Valid) :
    ObservedEndpoints s m (fun _ => none) := by
  refine ⟨fun tag => empty.slice (by cases tag <;> decide) valid, ?_, empty.slice (by decide) valid⟩
  have byte (i : Nat) (hi : i < 8) :
      m.read8 (fieldPtr s 120 + BitVec.ofNat 64 i) = 0 := by
    rw [field_shift]
    exact empty _ (caller_region_contains_offset _ valid (120 + i) (by change 120 + i < 3208; omega))
  change m.read64 (fieldPtr s 120) = 0#64
  unfold Arm64.Memory.read64
  rw [byte 0 (by decide), byte 1 (by decide), byte 2 (by decide), byte 3 (by decide), byte 4 (by decide), byte 5 (by decide), byte 6 (by decide), byte 7 (by decide)]
  rfl

end Discv5.ENRDecode.RISCV64
