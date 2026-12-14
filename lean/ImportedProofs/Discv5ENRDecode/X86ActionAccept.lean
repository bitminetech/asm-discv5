import ImportedProofs.Discv5ENRDecode.X86ActionMask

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

variable {wire : ByteArray} {rows : Array Record} {i n : Nat} {key value : Record} {s t : Cpu}
  {m last : Mem} {off : Nat} {flags : Val} {prev : Option Record} {result : Bool}

theorem action_accepted (wf : WellFormed rows wire) (inside : i < rows.size)
    (identity : wireRowBytes wire key = KEY_ID → itemAt rows wire i = .bytes schemeV4)
    (pub : wireRowBytes wire key = keySecp256k1 →
      ∃ b, itemAt rows wire i = .bytes b ∧ b.size = 33) :
    action wire key (recordAt rows i) ≠ .reject := by
  by_cases bytes : (recordAt rows i).kind = .bytes
  · have fields := (wf.record i inside).2.2
    rw [bytes] at fields
    have fit : (recordAt rows i).offset + (recordAt rows i).length ≤ wire.size := fields.2
    have val : itemAt rows wire i = .bytes (wireRowBytes wire (recordAt rows i)) := by
      rw [itemAt.eq_def, dif_pos inside]
      dsimp only
      rw [bytes]; rfl
    by_cases id : wireRowBytes wire key = KEY_ID
    · rw [action_id bytes fit id, if_pos (Item.bytes.inj (val.symm.trans (identity id)))]
      decide
    by_cases secp : wireRowBytes wire key = keySecp256k1
    · obtain ⟨b, eq, size⟩ := pub secp
      have len := (bytes_len fit).symm.trans ((congrArg ByteArray.size (Item.bytes.inj (val.symm.trans eq))).trans size)
      rw [action_secp bytes secp, if_pos len]
      decide
    · exact (action_other id secp _).2.1
  · simp [action, bytes]

def rowPair (wire : ByteArray) (rows : Array Record) (i : Nat) :=
  (wireRowBytes wire (recordAt rows i), itemAt rows wire (i+1))

theorem Admits.uncons (wf : WellFormed rows wire) (inside : i < rows.size)
    (ok : Admits wire rows prev i n) :
    (childIndices rows i rows.size).map (itemAt rows wire) =
      .bytes (rowPair wire rows i).1 :: (rowPair wire rows i).2 ::
        (childIndices rows (nextIndex rows i) rows.size).map (itemAt rows wire) := by
  have kind := ok.valid.1
  have items := (wf.record i inside).2.2
  rw [kind] at items
  rw [childIndices, if_pos inside, List.map_cons, items.1, Nat.max_self, childIndices, if_pos ok.present,
    List.map_cons, Nat.max_eq_right (wf.record _ ok.present).1]
  have val : itemAt rows wire i = .bytes (wireRowBytes wire (recordAt rows i)) := by
    rw [itemAt.eq_def, dif_pos inside]
    dsimp only
    rw [kind]; rfl
  rw [val]; rfl

end Discv5.ENRDecode.X86_64
