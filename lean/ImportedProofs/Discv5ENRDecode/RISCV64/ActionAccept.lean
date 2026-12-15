import ImportedProofs.Discv5ENRDecode.RISCV64.ActionMask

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

theorem action_accepted (wf : WellFormed rows input.bytes) (inside : i < rows.size)
    (identity : wireRowBytes input.bytes key = KEY_ID → itemAt rows input.bytes i = .bytes schemeV4)
    (pub : wireRowBytes input.bytes key = keySecp256k1 →
      ∃ b, itemAt rows input.bytes i = .bytes b ∧ b.size = 33) :
    action input key (recordAt rows i) ≠ .reject := by
  by_cases bytes : (recordAt rows i).kind = .bytes
  · have fields := (wf.record i inside).2.2
    rw [bytes] at fields
    have fit : (recordAt rows i).offset + (recordAt rows i).length ≤ input.bytes.size := fields.2
    have val : itemAt rows input.bytes i = .bytes (wireRowBytes input.bytes (recordAt rows i)) := by
      rw [itemAt.eq_def, dif_pos inside]
      dsimp only
      rw [bytes]; rfl
    by_cases id : wireRowBytes input.bytes key = KEY_ID
    · rw [action_id bytes fit id, if_pos (Item.bytes.inj (val.symm.trans (identity id)))]
      decide
    by_cases secp : wireRowBytes input.bytes key = keySecp256k1
    · obtain ⟨b, eq, size⟩ := pub secp
      have len := (bytes_len fit).symm.trans ((congrArg ByteArray.size (Item.bytes.inj (val.symm.trans eq))).trans size)
      rw [action_secp bytes secp, if_pos len]
      decide
    · exact (action_other id secp _).2.1
  · simp [action, bytes]

def rowPair (wire : ByteArray) (rows : Array Record) (i : Nat) :=
  (wireRowBytes wire (recordAt rows i), itemAt rows wire (i+1))

theorem Admits.uncons (wf : WellFormed rows input.bytes) (inside : i < rows.size)
    (ok : Admits input rows prev i n) :
    (childIndices rows i rows.size).map (itemAt rows input.bytes) =
      .bytes (rowPair input.bytes rows i).1 :: (rowPair input.bytes rows i).2 ::
        (childIndices rows (nextIndex rows i) rows.size).map (itemAt rows input.bytes) := by
  have kind := ok.valid.1
  have items := (wf.record i inside).2.2
  rw [kind] at items
  rw [childIndices, if_pos inside, List.map_cons, items.1, Nat.max_self, childIndices, if_pos ok.present,
    List.map_cons, Nat.max_eq_right (wf.record _ ok.present).1]
  have val : itemAt rows input.bytes i = .bytes (wireRowBytes input.bytes (recordAt rows i)) := by
    rw [itemAt.eq_def, dif_pos inside]
    dsimp only
    rw [kind]; rfl
  rw [val]; rfl

end Discv5.ENRDecode.RISCV64
