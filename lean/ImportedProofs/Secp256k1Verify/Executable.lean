import ImportedProofs.Secp256k1Verify.Spec
import Lean.Data.Json

namespace Discv5.Imported.Secp256k1Verify

open Secp256k1PointDouble (FieldElement)
open Secp256k1LiftX (prime sqrtExponent rhs rootCandidate liftX ProjectivePoint)

local instance : Fact (Nat.Prime order) := ⟨order_prime⟩

private def power : Nat → Nat → Nat → Nat
  | 0, _, _ => 1
  | fuel + 1, b, e =>
    let half := power fuel b (e / 2)
    ((half * half % prime) * (if e % 2 = 0 then 1 else b)) % prime

private theorem power_eq (fuel b e : Nat) (fits : e < 2 ^ fuel) :
    power fuel b e = b ^ e % prime := by
  induction fuel generalizing e with
  | zero =>
    have zero : e = 0 := by omega
    subst e
    rfl
  | succ fuel ih =>
    have within : e / 2 < 2 ^ fuel := by
      rw [pow_succ] at fits
      omega
    have factor : e = e / 2 + e / 2 + e % 2 := by omega
    rw [power, ih _ within]
    have tail : (if e % 2 = 0 then 1 else b) = b ^ (e % 2) := by
      split <;> rename_i h
      · simp [h]
      · have one : e % 2 = 1 := by omega
        simp [one]
    rw [tail]
    conv_rhs => rw [factor, pow_add, pow_add]
    rw [Nat.mul_mod (b ^ (e / 2) * b ^ (e / 2)), Nat.mul_mod (b ^ (e / 2))]
    simpa only [Nat.mod_mod] using
      (Nat.mul_mod ((b ^ (e / 2) % prime * (b ^ (e / 2) % prime)) % prime) (b ^ (e % 2)) prime)

private def lift (tag x : Nat) : Option ProjectivePoint :=
  if (tag = 2 ∨ tag = 3) ∧ x < prime then
    let y := power 256 (rhs x) sqrtExponent
    if y ^ 2 % prime = rhs x then
      some ⟨x, if y % 2 = tag % 2 then y else (prime - y) % prime, 1⟩
    else none
  else none

private theorem lift_eq (tag x : Nat) : lift tag x = liftX tag x := by
  have checked := power_eq 256 (rhs x) sqrtExponent (by decide +kernel)
  unfold lift liftX
  rw [show power 256 (rhs x) sqrtExponent = rootCandidate x from checked]

def executable (input : Input) : Result :=
  match lift input.tag input.x with
  | none => .invalidKey
  | some key =>
    .checked (if signatureAllowed input.r input.s then
      let w := inverse input.s
      let u₁ := ((input.hash : ZMod order) * w).val
      let u₂ := ((input.r : ZMod order) * w).val
      checkPoint input.r (verificationPoint (some ((key.x : FieldElement), (key.y : FieldElement))) u₁ u₂)
    else false)

theorem executable_eq (input : Input) : executable input = reference input := by
  simp only [executable, reference, lift_eq]
  rfl

open Lean (Json)

private def digit (c : Char) : Except String Nat :=
  if '0' ≤ c && c ≤ '9' then .ok (c.toNat - '0'.toNat)
  else if 'a' ≤ c && c ≤ 'f' then .ok (10 + c.toNat - 'a'.toNat)
  else .error s!"invalid hexadecimal digit {c}"

private def parseOctets : List Char → Except String (List UInt8)
  | [] => pure []
  | high :: low :: rest => do
    let a ← digit high
    let b ← digit low
    let tail ← parseOctets rest
    return UInt8.ofNat (16 * a + b) :: tail
  | [_] => .error "incomplete hexadecimal octet"

private def hexField (row : Json) (name : String) : Except String (List UInt8) := do
  let txt ← (← row.getObjVal? name).getStr?
  parseOctets txt.toList

def runCase (row : Json) : Except String Unit := do
  let name ← (← row.getObjVal? "name").getStr?
  let key ← hexField row "key"
  let hash ← hexField row "hash"
  let signature ← hexField row "signature"
  let status ← (← row.getObjVal? "status").getNat?
  let result := executable (inputOfBytes key hash signature)
  let bytes ← match (← row.getObjVal? "output") with
    | .null => pure none
    | _ => some <$> hexField row "output"
  unless result.status == status && result.output == bytes do
    throw s!"vector {name} disagreed with the reference"

end Discv5.Imported.Secp256k1Verify

def main (args : List String) : IO Unit := do
  let [file] := args | throw (IO.userError "expected path to vector JSON")
  let input ← IO.FS.readFile file
  let parse : Except String Nat := do
    let tests ← (← Lean.Json.parse input).getArr?
    for row in tests do
      Discv5.Imported.Secp256k1Verify.runCase row
    return tests.size
  match parse with
  | .ok count => IO.println s!"{count} vectors passed"
  | .error description => throw (IO.userError description)
