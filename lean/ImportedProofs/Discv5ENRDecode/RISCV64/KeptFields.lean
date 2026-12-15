import ImportedProofs.Discv5ENRDecode.RISCV64.Held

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

theorem Buffers.hold_flag (b : Buffers s input size) (fit : j + len ≤ 3208)
    (sep : j + len ≤ 120 ∨ 128 ≤ j) (m : Memory) (x : Addr) : Held s m (setFlag s m x) j len :=
  b.hold_word (k := 120) fit (by decide) sep m _

theorem Buffers.hold_optional (b : Buffers s input size) (fit : j + len ≤ 3208)
    (sep : j + len ≤ 80 ∨ 128 ≤ j) (m : Memory) {a : Action}
    (valid : Action.valid input value a) (skip : a ≠ .secp) :
    Held s m (actionMemory s input value m a) j len := by
  cases a with
  | ignore | reject | identity => exact fun _ _ _ => rfl
  | ipv4 =>
    exact (b.hold_move (k := 80) (width := 4) fit (by decide) (by omega) m _).trans
      (b.hold_flag fit (by omega) _ _)
  | ipv6 =>
    exact (b.hold_move (k := 96) (width := 16) fit (by decide) (by omega) m _).trans
      (b.hold_flag fit (by omega) _ _)
  | port slot mask =>
    have range : slot = 88 ∨ slot = 112 := valid.2.2.imp And.left And.left
    exact (b.hold_word (k := slot) fit (by omega) (by omega) m _).trans
      (b.hold_flag fit (by omega) _ _)
  | secp => contradiction

theorem Buffers.hold_fields (b : Buffers s input size) (fit : j + len ≤ 3208)
    (opt : j + len ≤ 80 ∨ 128 ≤ j) (pub : j + len ≤ 32 ∨ 65 ≤ j)
    (m : Memory) (key value : Record) :
    Held s m (actionMemory s input value m (action input key value)) j len := by
  by_cases yes : action input key value = .secp
  · rw [yes]
    exact b.hold_move (k := 32) (width := 33) fit (by decide) pub m _
  · exact b.hold_optional fit opt m (action_valid _ _ _) yes

theorem Iteration.held (writes : Iteration s input rows i n (savedLength s m (recordAt rows i)) last)
    (b : Buffers s input size) (fit : j + len ≤ 3208) (room : n < 128)
    (opt : j + len ≤ 80 ∨ 128 ≤ j) (pub : j + len ≤ 32 ∨ 65 ≤ j)
    (sep : j + len ≤ 136 + 24*n ∨ 136 + 24*n + 24 ≤ j) : Held s m last j len := by
  rw [writes.mem]
  exact ((b.hold_local fit 112 (by decide) m _).trans (b.hold_pair fit room sep _ _ _)).trans
    (b.hold_fields fit opt pub _ _ _)

theorem Emitted.held (em : Emitted s input rows i n m last pairs)
    (b : Buffers s input size) (fit : j + len ≤ 3208)
    (opt : j + len ≤ 80 ∨ 128 ≤ j) (pub : j + len ≤ 32 ∨ 65 ≤ j)
    (sep : j + len ≤ 136 + 24*n) : Held s m last j len := by
  induction em with
  | done => exact fun _ _ _ => rfl
  | step _ _ _ room _ writes _ ih =>
    exact (writes.held b fit room opt pub (.inl sep)).trans (ih (by omega))

end Discv5.ENRDecode.RISCV64
