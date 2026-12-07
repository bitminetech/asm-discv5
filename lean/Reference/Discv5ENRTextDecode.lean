import Std

namespace Discv5.ENRTextDecode

def upper (byte : BitVec 8) : Prop := 65 ≤ byte.toNat ∧ byte.toNat ≤ 90
def lower (byte : BitVec 8) : Prop := 97 ≤ byte.toNat ∧ byte.toNat ≤ 122
def digit (byte : BitVec 8) : Prop := 48 ≤ byte.toNat ∧ byte.toNat ≤ 57

instance (b : BitVec 8) : Decidable (upper b) := inferInstanceAs (Decidable (_ ∧ _))
instance (b : BitVec 8) : Decidable (lower b) := inferInstanceAs (Decidable (_ ∧ _))
instance (b : BitVec 8) : Decidable (digit b) := inferInstanceAs (Decidable (_ ∧ _))

/-- RFC 4648 URL-safe alphabet. The assembly accepts the final partial quantum
and drops its unused bits. -/
def alphabet (char : BitVec 8) : Option (BitVec 6) :=
  let n := char.toNat
  if upper char then some (BitVec.ofNat 6 (n - 65))
  else if lower char then some (BitVec.ofNat 6 (n - 97 + 26))
  else if digit char then some (BitVec.ofNat 6 (n - 48 + 52))
  else if char = 45#8 then some 62
  else if char = 95#8 then some 63
  else none

def firstByte (a b : BitVec 6) : BitVec 8 :=
  ((a ++ b) >>> 4).truncate 8

def secondByte (b c : BitVec 6) : BitVec 8 :=
  ((b ++ c) >>> 2).truncate 8

def thirdByte (c d : BitVec 6) : BitVec 8 :=
  (c ++ d).truncate 8

/-- Decode in independent Base64 quanta. A short final quantum contributes only
its whole output bytes. -/
def groups : List (BitVec 6) → List (BitVec 8)
  | a :: b :: c :: d :: rest =>
    firstByte a b :: secondByte b c :: thirdByte c d :: groups rest
  | [a, b, c] => [firstByte a b, secondByte b c]
  | [a, b] => [firstByte a b]
  | _ => []

def payload (text : List (BitVec 8)) : Option (List (BitVec 6)) :=
  match text with
  | e :: n :: r :: colon :: body =>
    if e = 101#8 ∧ n = 110#8 ∧ r = 114#8 ∧ colon = 58#8 ∧ body.length % 4 ≠ 1 then
      body.mapM alphabet
    else none
  | _ => none

inductive Result where
  | invalidText
  | smallBuffer
  | decoded (bytes : List (BitVec 8))
  deriving DecidableEq

def reference (text : List (BitVec 8)) (recordSize : Nat) : Result :=
  match payload text with
  | none => .invalidText
  | some sextets =>
    let bytes := groups sextets
    if 24 + bytes.length ≤ recordSize then .decoded bytes else .smallBuffer

def Result.status : Result → BitVec 64
  | .invalidText => 5
  | .smallBuffer => 1
  | .decoded _ => 0

end Discv5.ENRTextDecode
