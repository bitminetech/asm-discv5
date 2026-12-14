import ImportedProofs.Discv5ENRDecode.X86ScanReference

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

theorem bytes_len (fit : value.offset + value.length ≤ wire.size) :
    (wireRowBytes wire value).size = value.length := by
  rw [wireRowBytes, ByteArray.size_extract, Nat.min_eq_left fit, Nat.add_sub_cancel_left]

theorem identity_iff (fit : value.offset + value.length ≤ wire.size) :
    validIdentity wire value ↔ wireRowBytes wire value = schemeV4 := by
  have same : twoBytes 0x76 0x34 = schemeV4 := by decide +kernel
  rw [validIdentity, same]
  exact ⟨And.right, fun yes => ⟨(bytes_len fit).symm.trans ((congrArg ByteArray.size yes).trans rfl), yes⟩⟩

theorem action_id (bytes : value.kind = .bytes) (fit : value.offset + value.length ≤ wire.size)
    (id : wireRowBytes wire key = KEY_ID) :
    action wire key value = if wireRowBytes wire value = schemeV4 then .identity else .reject := by
  simp only [action, bytes, id, identity_iff fit, ↓reduceIte]

theorem action_secp (bytes : value.kind = .bytes) (secp : wireRowBytes wire key = keySecp256k1) :
    action wire key value = if value.length = 33 then .secp else .reject := by
  simp only [action, bytes, secp, show keySecp256k1 ≠ KEY_ID by decide +kernel,
    show keySecp256k1 ≠ KEY_IP by decide +kernel,
    show keySecp256k1 ≠ KEY_UDP by decide +kernel,
    show keySecp256k1 ≠ KEY_IP6 by decide +kernel,
    show keySecp256k1 ≠ KEY_UDP6 by decide +kernel,
    ↓reduceIte]

theorem action_other (id : wireRowBytes wire key ≠ KEY_ID)
    (secp : wireRowBytes wire key ≠ keySecp256k1) (value : Record) :
    (action wire key value).mask = 0 ∧ action wire key value ≠ .reject ∧ action wire key value ≠ .secp := by
  simp only [action, id, secp, ↓reduceIte]
  split_ifs <;> decide

theorem action_mask (wf : WellFormed rows wire) (inside : i < rows.size) (key : Record) :
    (action wire key (recordAt rows i)).mask =
      requiredPairMask (wireRowBytes wire key) (itemAt rows wire i) := by
  rw [itemAt.eq_def, dif_pos inside]
  dsimp only
  cases kind : (recordAt rows i).kind with
  | list => simp [action, kind, requiredPairMask, Action.mask]
  | bytes =>
    have fields := (wf.record _ inside).2.2
    rw [kind] at fields
    have fit : (recordAt rows i).offset + (recordAt rows i).length ≤ wire.size := fields.2
    change _ = requiredPairMask _ (.bytes (wireRowBytes wire (recordAt rows i)))
    by_cases id : wireRowBytes wire key = KEY_ID
    · rw [action_id kind fit id, requiredPairMask]
      simp only [id, show KEY_ID ≠ keySecp256k1 by decide +kernel, true_and, false_and, ↓reduceIte]
      split <;> rfl
    by_cases secp : wireRowBytes wire key = keySecp256k1
    · rw [action_secp kind secp, requiredPairMask]
      simp only [secp, show keySecp256k1 ≠ KEY_ID by decide +kernel, false_and, true_and,
        ↓reduceIte, bytes_len fit]
      split <;> rfl
    · rw [(action_other id secp _).1]
      simp [requiredPairMask, id, secp]

end Discv5.ENRDecode.X86_64
