import ImportedProofs.Discv5ENRDecode.ScalarPin
import ImportedProofs.Discv5ENRDecode.X86WalkRead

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

open Rlp.Reference
open Portable (wireRowBytes)
open EthLib.Networking.Enr (Enr KEY_ID KEY_IP KEY_UDP KEY_IP6 KEY_UDP6 keyLt checkKeys flatten)
open EthLib.Serialization.Rlp (Item)

set_option maxRecDepth 12000
set_option maxHeartbeats 3000000

open EthLib.Base
open EthLib.Serialization.Rlp (Codec RlpError)

theorem wireRowBytes_item {wire rows i}
    (inside : i < rows.size) (kind : (recordAt rows i).kind = .bytes) :
    itemAt rows wire i = .bytes (wireRowBytes wire (recordAt rows i)) := by
  rw [itemAt.eq_def, dif_pos inside]
  dsimp only
  rw [kind]
  rfl

theorem sequence_ofTable {wire rows}
    (wf : WellFormed rows wire) (shape : Portable.sequenceShape wire rows) :
    (Codec.ofItem (itemAt rows wire 2) : Except RlpError UInt64) =
      .ok (UInt64.ofNat (sequenceNumber wire rows)) := by
  obtain ⟨⟨inside, kind⟩, width, canonical⟩ := shape
  let row := recordAt rows 2
  let data := wireRowBytes wire row
  have fields := (wf.record 2 inside).2.2
  rw [kind] at fields
  have fit : row.offset + row.length ≤ wire.size := fields.2
  have len : data.size = row.length := by
    unfold data wireRowBytes
    rw [ByteArray.size_extract, Nat.min_eq_left fit, Nat.add_sub_cancel_left]
  have bytes : data.data.toList = (List.range row.length).map (fun i => wire.data[row.offset + i]!) :=
    (row_bytes fit).symm
  have leading : data.data.toList.head? ≠ some (0 : UInt8) := by
    intro equal
    rw [List.head?_eq_getElem?, bytes, List.getElem?_map] at equal
    rcases canonical with empty | nonzero
    · change row.length = 0 at empty
      simp [empty] at equal
    · by_cases none : row.length = 0
      · simp [none] at equal
      · rw [List.getElem?_eq_getElem (by simp only [List.length_range]; omega),
          List.getElem_range] at equal
        exact nonzero (Option.some.inj (by simpa only [Nat.add_zero, Option.map_some] using equal))
  have below := ByteOrder.ofBE_lt data.data.toList
  rw [Array.length_toList] at below
  change ByteOrder.ofBE data.data.toList < 256 ^ data.size at below
  rw [len] at below
  have power : 256 ^ row.length ≤ 256 ^ 8 := Nat.pow_le_pow_right (by decide) width
  have word : ByteOrder.ofBE data.data.toList < 2 ^ 64 :=
    Nat.lt_of_lt_of_le below (power.trans_eq (by decide))
  have rowValue : sequenceNumber wire rows = ByteOrder.ofBE data.data.toList := by
    unfold sequenceNumber rowBytes
    rw [bytes,load_eq_ofBE]
  rw [wireRowBytes_item inside kind, rowValue]
  change (do return UInt64.ofNat (← (Item.bytes data).toScalarBelow 64)) = .ok _
  simp only [Item.toScalarBelow, scalar_bytes, if_neg leading, bind, Except.bind,
    if_pos word, pure, Except.pure]


end Discv5.ENRDecode.X86_64
