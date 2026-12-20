import ImportedProofs.Secp256k1Sign.SupplierScan
import ImportedProofs.Secp256k1Sign.Identity
import ImportedProofs.Secp256k1Sign.Record

namespace Discv5.Imported.Secp256k1Sign.Supplier
open EthLibIdentity.Cryptography.Secp256k1
open EthLibIdentity.Cryptography.Secp256k1.Ecdsa
open Crypto.Secp256k1
open Crypto.Secp256k1.Sign (Result)
set_option maxHeartbeats 1900000
set_option maxRecDepth 14000
attribute [local irreducible] Sign.scan scan

theorem hash_int (hash : Vector UInt8 32) :
    EthLib.Cryptography.Secp256k1.Ecdsa.hashToInt hash = hashToInt hash :=
  read hash.toList

theorem result (key hash : Vector UInt8 32)
    (h : ofBytesBE key.toList < Fn.modulus) :
    Sign.reference key hash = translate (Ecdsa.sign ⟨ofBytesBE key.toList,h⟩ hash) := by
  let d : Fn := ⟨ofBytesBE key.toList,h⟩
  rw [← Sign.fixed_eq_reference,Sign.fixed]
  dsimp only
  rw [read,dif_pos (show ofBytesBE key.toList < EthLib.Cryptography.Secp256k1.Fn.modulus from h),← run_exact,run]
  split
  · rename_i hz
    rw [if_pos (show d = 0 from hz)]
    rfl
  · rename_i nz
    rw [if_neg (show d ≠ 0 from nz),hash_int]
    have start := seed d hash
    obtain ⟨mid,_,ready⟩ := seed_calls d hash
    exact (congrArg (fun s => Sign.finish (Sign.scan d (Fin.ofNat _ (hashToInt hash))
      MAX_NONCES s none)) start).trans (scan_eq d _ _ _ ready.ready)

theorem out_of_range (key hash : Vector UInt8 32)
    (bad : Fn.modulus ≤ ofBytesBE key.toList) :
    Sign.reference key hash = .invalidKey := by
  rw [Sign.reference,read,dif_neg (show ¬ofBytesBE key.toList <
    EthLib.Cryptography.Secp256k1.Fn.modulus from Nat.not_lt.mpr bad)]

def localStatus (r : Result) : Nat := if r.status = 4 then 2 else r.status

def status : Except Secp256k1Error ByteArray → Nat
  | .error .noNonce => 22
  | .error .unrecoverableNonce => 23
  | .error _ => 2
  | .ok _ => 0

def Agrees (r : Result) (out : Except Secp256k1Error ByteArray) : Prop :=
  localStatus r = status out ∧ r.output = out.toOption

theorem encode_agrees (v : Raw) : Agrees (translate v) (IDSign.encode v) := by
  cases v with
  | error e => cases e <;> exact ⟨rfl,rfl⟩
  | ok t =>
    obtain ⟨r,s,b⟩ := t
    refine ⟨rfl,?_⟩
    change some (EthLib.Cryptography.Rfc6979.int2octets r.val ++
      EthLib.Cryptography.Rfc6979.int2octets s.val) = some _
    rw [int_octets,int_octets]
    apply congrArg some
    apply ByteArray.ext
    apply Array.ext'
    simp [int2octets]

theorem identity (x : IDSign.Input) :
    Agrees (Sign.reference x.privateKey (Crypto.Reference.digest x.preimage)) (IDSign.reference x) := by
  rw [IDSign.linked_digest]
  by_cases h : x.scalar < Fn.modulus
  · rw [result _ _ h,← IDSign.linked_sign x h,IDSign.linked_digest,run_exact]
    exact encode_agrees _
  · have bad := Nat.le_of_not_gt h
    rw [out_of_range _ _ bad,IDSign.invalid x bad]
    exact ⟨rfl,rfl⟩

theorem record (x : RecordBuild.Input) (key : Vector UInt8 32)
    (h : ofBytesBE key.toList < Fn.modulus) :
    Agrees (Sign.reference key (RecordBuild.digest x))
      (RecordBuild.signRecord x ⟨ofBytesBE key.toList,h⟩) := by
  rw [result _ _ h]
  exact encode_agrees _

end Discv5.Imported.Secp256k1Sign.Supplier
