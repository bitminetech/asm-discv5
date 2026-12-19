import ImportedProofs.Secp256k1Sign.Mac

namespace Discv5.Imported.Secp256k1Sign
open EthLibIdentity.Cryptography.Secp256k1
open EthLibIdentity.Cryptography.Secp256k1.Ecdsa

set_option maxHeartbeats 1500000
set_option maxRecDepth 12000

def start : NonceState :=
  ⟨⟨Array.replicate 32 0⟩,⟨Array.replicate 32 1⟩⟩

def suffix (tag : UInt8) (d : Fn) (hash : Vector UInt8 32) : ByteArray :=
  ⟨#[tag]⟩ ++ (int2octets d.val ++ int2octets (hashToInt hash % Fn.modulus))

theorem suffix_size (tag : UInt8) (d : Fn) (hash : Vector UInt8 32) :
    (suffix tag d hash).size = 65 := by
  have len (x : Nat) : (int2octets x).size = 32 := by
    change (toBytesBE 32 x).toArray.size = 32
    rw [List.size_toArray,length_toBytesBE]
  rw [suffix,ByteArray.size_append,ByteArray.size_append,len,len]
  rfl

theorem seed_eq (d : Fn) (hash : Vector UInt8 32) :
    nonceSeed d hash = update (update start (suffix 0 d hash)) (suffix 1 d hash) := by
  simp only [nonceSeed,start,suffix,update,mac,ByteArray.append_assoc]

structure Refresh (s : NonceState) (extra : ByteArray) (out : NonceState) : Prop where
  first : Mac s.key (s.value ++ extra) out.key
  second : Mac out.key s.value out.value
  ready : Initialized out

theorem seed_calls (d : Fn) (hash : Vector UInt8 32) :
    ∃ mid, Refresh start (suffix 0 d hash) mid ∧
      Refresh mid (suffix 1 d hash) (nonceSeed d hash) := by
  have initial : Initialized start := ⟨rfl,rfl⟩
  obtain ⟨a,b,c⟩ := update_calls initial (suffix_size 0 d hash).le
  obtain ⟨p,q,u⟩ := update_calls c (suffix_size 1 d hash).le
  rw [seed_eq]
  exact ⟨_,⟨a,b,c⟩,⟨p,q,u⟩⟩

/-- A schedule records all HMAC lengths, including the rejection-state
    update after selection. No branch depends on the selected round. -/
inductive Rounds (d e : Fn) :
    Nat → NonceState → Option Raw → List Nat → Option Raw → Prop where
  | done {s selected} : Rounds d e 0 s selected [] selected
  | more {s n selected lengths result}
      (value : Mac s.key s.value (nonceNext s).2.value)
      (advance : Refresh (nonceNext s).2 ⟨#[0]⟩ (nonceReject (nonceNext s).2))
      (rest : Rounds d e n (nonceReject (nonceNext s).2)
        (selected.or (candidate d e (nonceNext s).1)) lengths result) :
      Rounds d e (n+1) s selected (32 :: 33 :: 32 :: lengths) result

def lengths : Nat → List Nat
  | 0 => []
  | n+1 => 32 :: 33 :: 32 :: lengths n

theorem rounds (d e : Fn) (n : Nat) (s : NonceState) (selected : Option Raw)
    (ok : Initialized s) : Rounds d e n s selected (lengths n) (scan d e n s selected) := by
  induction n generalizing s selected with
  | zero => exact .done
  | succ n ih =>
    obtain ⟨a,b,c,ready⟩ := next_calls ok
    exact .more a ⟨b,c,ready⟩ (ih _ _ ready)

theorem Rounds.exact_result {d e : Fn} {n s picked events result}
    (h : Rounds d e n s picked events result) :
    events = lengths n ∧ result = scan d e n s picked := by
  induction h with
  | done => exact ⟨rfl,rfl⟩
  | more _ _ _ ih => exact ⟨by rw [ih.1]; rfl,ih.2⟩

theorem schedule (d : Fn) (hash : Vector UInt8 32) (valid : d ≠ 0) :
    ∃ mid out, Refresh start (suffix 0 d hash) mid ∧
      Refresh mid (suffix 1 d hash) (nonceSeed d hash) ∧
      Rounds d (Fin.ofNat _ (hashToInt hash)) MAX_NONCES (nonceSeed d hash) none
        (lengths MAX_NONCES) out ∧ normalize (finish out) = Ecdsa.sign d hash := by
  obtain ⟨mid,p,q⟩ := seed_calls d hash
  rw [← run_exact,run,if_neg valid]
  exact ⟨mid,_,p,q,rounds _ _ _ _ _ q.ready,rfl⟩

theorem call_count : ([97,32,97,32] ++ lengths MAX_NONCES).length = 52 := by decide +kernel

end Discv5.Imported.Secp256k1Sign
