import ImportedProofs.Discv5ENRDecode.RISCV64.PairWalk
import ImportedProofs.Discv5ENRDecode.RISCV64.RequiredFields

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

def Action.mask : Action → Addr
  | .identity => 1
  | .secp => 2
  | _ => 0

theorem action_mask_or (flags : Addr) (a : Action) : actionMask flags a = flags ||| a.mask := by
  cases a <;> simp [actionMask, Action.mask]

theorem bytes_len (fit : value.offset + value.length ≤ wire.size) :
    (wireRowBytes wire value).size = value.length := by
  rw [wireRowBytes, ByteArray.size_extract, Nat.min_eq_left fit, Nat.add_sub_cancel_left]

theorem identity_iff (fit : value.offset + value.length ≤ wire.size) :
    validIdentity wire value ↔ wireRowBytes wire value = schemeV4 := by
  rw [validIdentity]
  exact ⟨And.right, fun yes => ⟨(bytes_len fit).symm.trans ((congrArg ByteArray.size yes).trans rfl), yes⟩⟩

theorem action_id (bytes : value.kind = .bytes) (fit : value.offset + value.length ≤ input.bytes.size)
    (id : wireRowBytes input.bytes key = KEY_ID) :
    action input key value = if wireRowBytes input.bytes value = schemeV4 then .identity else .reject := by
  simp only [action, byteAction, bytes, id, identity_iff fit, ↓reduceIte]

theorem action_secp (bytes : value.kind = .bytes) (secp : wireRowBytes input.bytes key = keySecp256k1) :
    action input key value = if value.length = 33 then .secp else .reject := by
  simp only [action, byteAction, bytes, secp, show keySecp256k1 ≠ KEY_ID by decide +kernel,
    show keySecp256k1 ≠ KEY_IP by decide +kernel,
    show keySecp256k1 ≠ KEY_UDP by decide +kernel,
    show keySecp256k1 ≠ KEY_IP6 by decide +kernel,
    show keySecp256k1 ≠ KEY_UDP6 by decide +kernel,
    ↓reduceIte]

theorem action_other (id : wireRowBytes input.bytes key ≠ KEY_ID)
    (secp : wireRowBytes input.bytes key ≠ keySecp256k1) (value : Record) :
    (action input key value).mask = 0 ∧ action input key value ≠ .reject ∧ action input key value ≠ .secp := by
  simp only [action, byteAction, id, secp, ↓reduceIte]
  split_ifs <;> decide

theorem action_mask (wf : WellFormed rows input.bytes) (inside : i < rows.size) (key : Record) :
    (action input key (recordAt rows i)).mask =
      requiredPairMask (wireRowBytes input.bytes key) (itemAt rows input.bytes i) := by
  rw [itemAt.eq_def, dif_pos inside]
  dsimp only
  cases kind : (recordAt rows i).kind with
  | list => simp [action, kind, requiredPairMask, Action.mask]
  | bytes =>
    have fields := (wf.record _ inside).2.2
    rw [kind] at fields
    have fit : (recordAt rows i).offset + (recordAt rows i).length ≤ input.bytes.size := fields.2
    change _ = requiredPairMask _ (.bytes (wireRowBytes input.bytes (recordAt rows i)))
    by_cases id : wireRowBytes input.bytes key = KEY_ID
    · rw [action_id kind fit id, requiredPairMask]
      simp only [id, show KEY_ID ≠ keySecp256k1 by decide +kernel, true_and, false_and, ↓reduceIte]
      split <;> rfl
    by_cases secp : wireRowBytes input.bytes key = keySecp256k1
    · rw [action_secp kind secp, requiredPairMask]
      simp only [secp, show keySecp256k1 ≠ KEY_ID by decide +kernel, false_and, true_and,
        ↓reduceIte, bytes_len fit]
      split <;> rfl
    · rw [(action_other id secp _).1]
      simp [requiredPairMask, id, secp]

end Discv5.ENRDecode.RISCV64
