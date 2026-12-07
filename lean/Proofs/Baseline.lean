import Init

namespace Discv5.Baseline

abbrev Address := BitVec 64

/-- A caller-authorized contiguous extent. Sizes describe accessible bytes. -/
structure Region where
  base : Address
  size : Nat

def Region.Valid (r : Region) : Prop :=
  r.base.toNat + r.size ≤ 2 ^ 64

def Region.Contains (r : Region) (a : Address) : Prop :=
  r.base.toNat ≤ a.toNat ∧ a.toNat < r.base.toNat + r.size

def Region.Disjoint (left right : Region) : Prop :=
  ∀ a, left.Contains a → ¬right.Contains a

/-- Byte layout for little-endian A64 instruction fetch. -/
def arm64Image (words : List (BitVec 32)) : List UInt8 :=
  words.flatMap fun word => (List.range 4).map fun i => UInt8.ofNat (word.toNat >>> (8 * i))

/-- Target-specific propositions over the same entry requirements and program.
`image` is the exact instruction image used by that program. -/
structure Requirements where
  image : List UInt8
  reference : Prop
  abi : Prop
  memorySafety : Prop
  termination : Prop
  concurrency : Prop
  publicTrace : Prop
  disclosure : Prop
  timing : Prop
  effects : Prop

structure Equal (r : Requirements) : Prop where
  reference : r.reference
  abi : r.abi
  memorySafety : r.memorySafety
  termination : r.termination
  concurrency : r.concurrency
  publicTrace : r.publicTrace
  disclosure : r.disclosure
  timing : r.timing
  effects : r.effects

end Discv5.Baseline
