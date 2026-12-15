import ImportedProofs.Discv5ENRDecode.RISCV64.PublishedKey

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

def signatureRow (s : CPU) (m : Memory) := m.read64 (frameBase s + 120#64)

theorem Buffers.row_keep (b : Buffers s input size)
    (frame : ∀ a, ¬(outputBuffer s).Contains a → m'.cells a = m.cells a) :
    signatureRow s m' = signatureRow s m := by
  apply entry_read64_cells
  intro i hi
  apply frame
  intro hit
  apply b.outputStack _ ⟨hit, b.local_inside (d := 120) (by decide) _ ?_⟩
  rw [show 120#64 = BitVec.ofNat 64 120 from rfl, ← local_base]
  exact caller_region_contains_offset _ (b.local_valid (by decide)) i hi

theorem Buffers.row_word (b : Buffers s input size) (m : Memory) (x : Addr)
    (fit : j + 8 ≤ 3208) :
    signatureRow s (m.write64 (fieldPtr s j) x) = signatureRow s m :=
  b.row_keep (b.write_output_frame (u := {s with mem := m})
    (v := {s with mem := m.write64 (fieldPtr s j) x}) j x fit rfl)

theorem Buffers.row_move (b : Buffers s input size) (m : Memory) (x : Addr)
    (fit : j + len ≤ 3208) :
    signatureRow s (moved m x (fieldPtr s j) len) = signatureRow s m :=
  b.row_keep (fun a away => moved_outside _ (fun hit => away (b.field_inside fit a hit)))

theorem Buffers.row_flag (b : Buffers s input size) (m : Memory) (x : Addr) :
    signatureRow s (setFlag s m x) = signatureRow s m :=
  b.row_word (j := 120) m _ (by decide)

theorem Buffers.row_action (b : Buffers s input size) (m : Memory) {a : Action}
    (valid : Action.valid input value a) :
    signatureRow s (actionMemory s input value m a) = signatureRow s m := by
  cases a with
  | ignore | reject | identity => rfl
  | ipv4 | ipv6 => simp only [actionMemory, b.row_flag]; exact b.row_move _ _ (by decide)
  | secp => exact b.row_move (j := 32) (len := 33) _ _ (by decide)
  | port slot mask =>
    have range : slot = 88 ∨ slot = 112 := valid.2.2.imp And.left And.left
    rw [actionMemory, setPort, b.row_flag]
    exact b.row_word (j := slot) _ _ (by omega)

theorem Iteration.row (w : Iteration s input rows i n (savedLength s m (recordAt rows i)) last)
    (b : Buffers s input size) (room : n < 128) : signatureRow s last = signatureRow s m := by
  rw [w.mem, pairAction, b.row_action _ (action_valid _ _ _)]
  have frame := b.pair_frame room (savedLength s m (recordAt rows i))
    (recordAt rows i) (recordAt rows (i+1))
  apply Eq.trans (b.row_keep (fun a away => frame a (fun hit => away (b.slot_inside room a hit))))
  exact write64_keeps_slot m (frameBase s) 120 112 _ (.inr (by decide)) (by decide)

theorem Emitted.row (em : Emitted s input rows i n m last pairs) (b : Buffers s input size) :
    signatureRow s last = signatureRow s m := by
  induction em with
  | done => rfl
  | step _ _ _ room _ writes _ ih => exact ih.trans (writes.row b room)

end Discv5.ENRDecode.RISCV64
