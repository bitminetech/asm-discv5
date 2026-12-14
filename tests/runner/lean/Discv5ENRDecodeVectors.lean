import ImportedProofs.Discv5ENRDecode.Reference

open Discv5.ENRDecode
open Discv5.Imported

namespace Discv5.ENRDecode.VectorChecking

open Secp256k1LiftX (prime sqrtExponent rhs ProjectivePoint)

/-- Reduce during exponentiation to evaluate the same field square root. -/
def lift (tag x : Nat) : Option ProjectivePoint :=
  if (tag = 2 ∨ tag = 3) ∧ x < prime then
    let y := Nat.powMod (rhs x) sqrtExponent prime
    if y ^ 2 % prime = rhs x then
      some ⟨x, if y % 2 = tag % 2 then y else (prime - y) % prime, 1⟩
    else none
  else none

theorem lift_eq : lift = Secp256k1LiftX.liftX := by
  funext tag x
  simp only [lift, Nat.powMod_def, Secp256k1LiftX.liftX, Secp256k1LiftX.rootCandidate]

def decompress (tag x : Nat) : Option (List UInt8) :=
  (lift tag x).map fun p => Secp256k1Decompress.coordinateBytes p.x ++ Secp256k1Decompress.coordinateBytes p.y

theorem decompress_eq : decompress = Secp256k1Decompress.reference := by
  funext tag x
  simp only [decompress, lift_eq, Secp256k1Decompress.reference]

open Secp256k1Verify

local instance : Fact (Nat.Prime order) := ⟨order_prime⟩

def verify (input : Input) : Result :=
  match lift input.tag input.x with
  | none => .invalidKey
  | some key =>
    .checked (if signatureAllowed input.r input.s then
      let w := inverse input.s
      let u₁ := ((input.hash : ZMod order) * w).val
      let u₂ := ((input.r : ZMod order) * w).val
      checkPoint input.r (verificationPoint (some ((key.x : ZMod prime), (key.y : ZMod prime))) u₁ u₂)
    else false)

theorem verify_eq : verify = Secp256k1Verify.reference := by
  funext input
  simp only [verify, lift_eq, Secp256k1Verify.reference]
  rfl

def ref := referenceUsing (checkV4Using
  (fun key => decompress (key.headD 0).toNat (Secp256k1Decompress.readCoordinate key.tail))
  (fun key digest signature => decide (verify (inputOfBytes key digest signature) = .checked true)))

theorem ref_eq : ref = Discv5.ENRDecode.reference := by
  simp only [ref, decompress_eq, verify_eq, Discv5.ENRDecode.reference, checkV4]
  rfl

end Discv5.ENRDecode.VectorChecking

open Discv5.ENRDecode.VectorChecking (ref)

structure Cursor where
  bytes : ByteArray
  position : Nat := 0

def Cursor.take (c : Cursor) (n : Nat) : Except String (ByteArray × Cursor) := do
  let stop := c.position + n
  if c.bytes.size < stop then throw "truncated ENR vector file"
  return (c.bytes.extract c.position stop, { c with position := stop })

def Cursor.word (c : Cursor) : Except String (Nat × Cursor) := do
  let (bytes, next) ← c.take 8
  let value := bytes.data.foldr (fun b acc => b.toNat + 256 * acc) 0
  return (value, next)

def Cursor.blob (c : Cursor) : Except String (ByteArray × Cursor) := do
  let (n, next) ← c.word
  next.take n

def checkCase (c : Cursor) : Except String Cursor := do
  let (kind, c) ← c.word
  if kind ≠ 1 then throw "expected an ENR case"
  let (nameBytes, c) ← c.blob
  let name := String.fromUTF8! nameBytes
  let (wire, c) ← c.blob
  let (want, c) ← c.word
  match ref 10239 wire with
  | .bufferTooSmall => pure ()
  | _ => throw s!"{name}: incorrect undersized scratch outcome"
  match ref 10240 wire with
  | .bufferTooSmall => throw s!"{name}: unexpected undersized scratch outcome"
  | .invalidRecord =>
    if want ≠ 4 then throw s!"{name}: reference rejected the record"
    return c
  | .checked record =>
    if want ≠ 0 then throw s!"{name}: reference accepted the record"
    let (fields, c) ← c.take 136
    let (pairs, c) ← c.blob
    let expected := (fields ++ pairs).data.toList ++ List.replicate (3208 - (136 + pairs.size)) 0
    let actual ← record.publish.mapError fun _ => s!"{name}: reference could not publish the record"
    if actual ≠ expected then throw s!"{name}: reference output differs from the vector"
    return c

def checkVectors (bytes : ByteArray) : Except String Nat := do
  let (magic, c) ← (Cursor.mk bytes 0).take 8
  if magic ≠ "DISCV5V1".toUTF8 then throw "wrong ENR vector magic"
  let (count, c) ← c.word
  let mut c := c
  for _ in [:count] do
    c ← checkCase c
  if c.position ≠ c.bytes.size then throw "trailing bytes in ENR vector file"
  return count

def main (args : List String) : IO Unit := do
  let [file] := args | throw (IO.userError "usage: lean --run Discv5ENRDecodeVectors.lean ENR_VECTOR_FILE")
  let bytes ← IO.FS.readBinFile file
  match checkVectors bytes with
  | .ok count => IO.println s!"PASS discv5_enr_decode EthLib reference: {count} cases"
  | .error message => throw (IO.userError message)
