import Models.Discv5IPLANARM64

namespace Discv5.IPLAN.ARM64

open Arm64

structure Plan where
  slots : List Nat
  lan : Bool

def planResult (front : List Nat) (lan : Bool) : Plan :=
  ⟨front ++ (if lan then [51, 52] else [49, 50]), lan⟩

def Plan.prepend (flow : Plan) (front : List Nat) : Plan := ⟨front ++ flow.slots, flow.lan⟩

def v4Test169 (first second : BitVec 8) : Plan :=
  if first = 169#8 then planResult [45, 46, 47, 48] (second == 254#8)
  else planResult [45, 46] false

def v4Test192 (first second : BitVec 8) : Plan :=
  if first = 192#8 then
    if second = 168#8 then planResult [40, 41, 42, 43] true
    else planResult [40, 41, 42, 43, 44] false
  else (v4Test169 first second).prepend [40, 41]

def v4Test172 (first second : BitVec 8) : Plan :=
  if first = 172#8 then
    if second &&& 0xf0#8 = 0x10#8 then planResult [34, 35, 36, 37, 38] true
    else planResult [34, 35, 36, 37, 38, 39] false
  else (v4Test192 first second).prepend [34, 35]

def v4Test10 (first second : BitVec 8) : Plan :=
  if first = 10#8 then planResult [32, 33] true
  else (v4Test172 first second).prepend [32, 33]

def v4Test127 (first second : BitVec 8) : Plan :=
  if first = 127#8 then planResult [30, 31] true
  else (v4Test10 first second).prepend [30, 31]

def v4Plan (first second : BitVec 8) : Plan := (v4Test127 first second).prepend [28, 29]

def v6LinkLocal (second : BitVec 8) : Plan :=
  if second &&& 0xc0#8 = 0x80#8 then planResult [23, 24, 25, 26] true
  else planResult [23, 24, 25, 26, 27] false

def v6TestFe (first second : BitVec 8) : Plan :=
  if first = 254#8 then (v6LinkLocal second).prepend [21, 22]
  else planResult [21, 22] false

def v6Nonzero (first second : BitVec 8) : Plan :=
  if first &&& 0xfe#8 = 0xfc#8 then planResult [17, 18, 19, 20] true
  else (v6TestFe first second).prepend [17, 18, 19, 20]

def v6Mapped (hi : BitVec 64) : Plan :=
  if hi.extractLsb' 0 32 = 0xffff0000#32 then
    (v4Plan (hi.extractLsb' 32 8) (hi.extractLsb' 40 8)).prepend [11, 12, 13, 14, 15, 16]
  else planResult [11, 12, 13, 14] false

def v6Zero (hi : BitVec 64) : Plan :=
  if hi = 0x0100000000000000#64 then planResult [7, 8, 9, 10] true
  else (v6Mapped hi).prepend [7, 8, 9, 10]

def v6Plan (a : AddressBytes) : Plan :=
  if a.first ≠ 0#64 then (v6Nonzero a.firstByte a.secondByte).prepend [4, 5, 6]
  else (v6Zero a.last).prepend [4, 5, 6]

def plan (family : BitVec 64) (a : AddressBytes) : Plan :=
  if family = 4#64 then (v4Plan a.firstByte a.secondByte).prepend [0, 1, 2, 3]
  else (v6Plan a).prepend [0, 1, 2, 3]

def v4Reads (p : Addr) : List (Addr × Nat) := [(p, 1), (p + 1#64, 1)]

def v6LinkLocalReads (p : Addr) (first : BitVec 8) : List (Addr × Nat) :=
  if first = 254#8 then [(p + 1#64, 1)] else []

def v6NonzeroReads (p : Addr) (first : BitVec 8) : List (Addr × Nat) :=
  (p, 1) :: (if first &&& 0xfe#8 = 0xfc#8 then [] else v6LinkLocalReads p first)

def v6MappedReads (p : Addr) (hi : BitVec 64) : List (Addr × Nat) :=
  if hi.extractLsb' 0 32 = 0xffff0000#32 then v4Reads (p + 12#64) else []

def v6ZeroReads (p : Addr) (hi : BitVec 64) : List (Addr × Nat) :=
  if hi = 0x0100000000000000#64 then [] else v6MappedReads p hi

def v6Reads (p : Addr) (a : AddressBytes) : List (Addr × Nat) :=
  [(p, 8), (p + 8#64, 8)] ++
    (if a.first ≠ 0#64 then v6NonzeroReads p a.firstByte else v6ZeroReads p a.last)

def publicReads (endpoint : Addr) (family : BitVec 64) (a : AddressBytes) : List (Addr × Nat) :=
  (endpoint + 8#64, 8) :: (if family = 4#64 then v4Reads (endpoint + 16#64) else v6Reads (endpoint + 16#64) a)

/-- The statically available successors of a site. Conditional successor
selection is the native instruction's data-dependent branch decision. -/
def edges (slot : Nat) : List Nat :=
  match instructions[slot]? with
  | some (.b offset) => [slot + offset.toNat / 4]
  | some (.bCond _ offset) | some (.cbz _ _ _ offset) => [slot + 1, slot + offset.toNat / 4]
  | some (.ret _) | none => []
  | _ => [slot + 1]

def pathFits : List Nat → Bool
  | [] => false
  | [slot] => match instructions[slot]? with
    | some (.ret _) => true
    | _ => false
  | slot :: next :: tail => (edges slot).contains next && pathFits (next :: tail)

end Discv5.IPLAN.ARM64
