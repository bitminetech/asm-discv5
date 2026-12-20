import Proofs.Secp256k1Sign.Schedule
import ImportedProofs.Secp256k1Sign.Schedule

namespace Discv5.Imported.Secp256k1Sign.Supplier
open EthLibIdentity.Cryptography.Secp256k1
open EthLibIdentity.Cryptography.Secp256k1.Ecdsa
open EthLib.Base

set_option maxRecDepth 16000
set_option maxHeartbeats 2400000

theorem read (xs : List UInt8) : ByteOrder.ofBE xs = ofBytesBE xs :=
  ByteOrder.ofBE_eq_foldl _

private theorem write (k n : Nat) (acc : List UInt8) :
    ByteOrder.toBE.go k n acc = toBytesBE k n ++ acc := by
  induction k generalizing n acc with
  | zero => rfl
  | succ k ih =>
    rw [ByteOrder.toBE.go,ih,toBytesBE,List.append_assoc,UInt8.ofNat_mod_size]
    rfl

theorem int_octets (n : Nat) :
    EthLib.Cryptography.Rfc6979.int2octets n = int2octets n := by
  simp only [EthLib.Cryptography.Rfc6979.int2octets,ByteOrder.toBE,write,
    List.append_nil,int2octets]

def state (s : NonceState) : EthLib.Cryptography.Rfc6979.NonceState := ⟨s.key,s.value⟩

def refresh (s : EthLib.Cryptography.Rfc6979.NonceState) (extra : ByteArray) :=
  let k := EthLib.Cryptography.Hash.Hmac.hmac s.key (s.value ++ extra)
  EthLib.Cryptography.Rfc6979.NonceState.mk k (EthLib.Cryptography.Hash.Hmac.hmac k s.value)

theorem update_eq (s : NonceState) (extra : ByteArray)
    (ok : Initialized s) (bound : extra.size ≤ 65) :
    refresh (state s) extra = state (update s extra) := by
  have first := (update_calls ok bound).1
  have second := (update_calls ok bound).2.1
  unfold refresh state update mac
  dsimp only
  rw [← hmac_agrees _ _ (by have := ok.1; omega) first.messageSize,
      ← hmac_agrees _ _ (show (mac s.key (s.value ++ extra)).size ≤ 64 from
        Nat.le_trans first.resultSize.le (by decide)) second.messageSize]

theorem seed (d : Fn) (hash : Vector UInt8 32) :
    EthLib.Cryptography.Secp256k1.Ecdsa.nonceSeed d hash = state (nonceSeed d hash) := by
  have init : Initialized start := ⟨rfl,rfl⟩
  have a := (update_calls init (suffix_size 0 d hash).le).2.2
  rw [seed_eq,← update_eq _ _ a (suffix_size 1 d hash).le,
    ← update_eq _ _ init (suffix_size 0 d hash).le]
  simp only [EthLib.Cryptography.Secp256k1.Ecdsa.nonceSeed,
    EthLib.Cryptography.Rfc6979.nonceSeed,refresh,state,start,suffix,int_octets,read,
    ByteArray.append_assoc]
  rfl

theorem next (s : NonceState) (ok : Initialized s) :
    EthLib.Cryptography.Rfc6979.nonceNext (state s) =
      ((nonceNext s).1,state (nonceNext s).2) := by
  simp only [EthLib.Cryptography.Rfc6979.nonceNext,state,nonceNext,read]
  rw [hmac_agrees _ _ (by rw [ok.1];decide) (by rw [ok.2];decide)]

theorem reject (s : NonceState) (ok : Initialized s) :
    EthLib.Cryptography.Rfc6979.nonceReject (state s) = state (nonceReject s) :=
  update_eq s ⟨#[0]⟩ ok (by decide +kernel)

end Discv5.Imported.Secp256k1Sign.Supplier
