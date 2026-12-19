import EthLibIdentity.Networking.Discv5.Identity

namespace Discv5.Imported.Secp256k1Sign
open EthLibIdentity.Cryptography.Secp256k1
open EthLibIdentity.Cryptography.Secp256k1.Ecdsa

set_option maxRecDepth 12000
set_option maxHeartbeats 1000000

abbrev Raw := Except Secp256k1Error (Fn × Fn × Bool)

/-- None means retry. A usable signature with an unrecoverable x coordinate
    ends the search with an error, even if a later candidate would succeed. -/
def classify (d e k : Fn) : Point → Option Raw
  | .infinity => none
  | .affine x y =>
    let r : Fn := Fin.ofNat _ x.val
    let s := k.inv * (e + r * d)
    if r = 0 ∨ s = 0 then none
    else if Fn.modulus ≤ x.val then some (.error .unrecoverableNonce)
    else some (.ok (r,s,decide (y.val % 2 = 1)))

def candidate (d e : Fn) (t : Nat) : Option Raw :=
  if ht : 0 < t ∧ t < Fn.modulus then
    let k : Fn := ⟨t,ht.2⟩
    classify d e k (Point.mul k Point.generator)
  else none

/-- Always compute the successor HMAC state and retain the earliest result. -/
def scan (d e : Fn) : Nat → NonceState → Option Raw → Option Raw
  | 0, _, found => found
  | n+1, state, found =>
    let (t,next) := nonceNext state
    scan d e n (nonceReject next) (found.or (candidate d e t))

def finish (x : Option Raw) : Raw := x.getD (.error .noNonce)

theorem preserve (d e : Fn) (n : Nat) (st : NonceState) (out : Raw) :
    scan d e n st (some out) = some out := by
  induction n generalizing st with
  | zero => rfl
  | succ n ih =>
    rw [scan]
    exact ih _

theorem one_step (d e : Fn) (n : Nat) (st : NonceState) :
    signWith d e (n+1) st =
      (candidate d e (nonceNext st).1).getD (signWith d e n (nonceReject (nonceNext st).2)) := by
  rw [signWith]
  cases draw : nonceNext st with
  | mk t next =>
    dsimp only
    unfold candidate
    split
    · rename_i h
      dsimp only
      cases point : Point.mul (⟨t,h.2⟩ : Fn) Point.generator with
      | infinity => rfl
      | affine x y =>
        simp only [classify]
        split
        · rfl
        · split <;> rfl
    · rfl

theorem scan_exact (d e : Fn) (n : Nat) (st : NonceState) :
    finish (scan d e n st none) = signWith d e n st := by
  induction n generalizing st with
  | zero => rfl
  | succ n ih =>
    rw [one_step,scan]
    dsimp only [Option.or]
    cases candidate d e (nonceNext st).1 with
    | none => exact ih _
    | some output => rw [preserve]; rfl

def normalize : Raw → Raw
  | .error err => .error err
  | .ok (r,s,odd) =>
    if isLowS s.val then .ok (r,s,odd) else .ok (r,-s,!odd)

def run (d : Fn) (hash : Vector UInt8 32) : Raw :=
  if d = 0 then .error .zeroPrivateKey else
    normalize (finish (scan d (Fin.ofNat _ (hashToInt hash)) MAX_NONCES (nonceSeed d hash) none))

theorem run_exact (d : Fn) (hash : Vector UInt8 32) : run d hash = Ecdsa.sign d hash := by
  unfold run Ecdsa.sign
  split
  · rfl
  rw [scan_exact]
  cases signWith d (Fin.ofNat _ (hashToInt hash)) MAX_NONCES (nonceSeed d hash) with
  | error => rfl
  | ok triple => obtain ⟨r,s,odd⟩ := triple; rfl

theorem budget : MAX_NONCES = 16 := rfl

end Discv5.Imported.Secp256k1Sign
