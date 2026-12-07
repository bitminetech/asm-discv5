import Init

namespace Discv5.Model.ByteEqual

/-- This loop abstraction records the two byte addresses read by each iteration in
execution order. Addresses here are mathematical naturals. Relating the abstraction
to bounded machine addresses and instruction execution is a separate obligation. -/
structure Scan where
  difference : BitVec 8
  reads : List (Nat × Nat)

/-- One iteration accumulates the bytewise XOR, then advances both read addresses.
Only the remaining length determines whether another iteration runs. -/
def scan (memory : Nat → BitVec 8) (a b : Nat) (difference : BitVec 8) : Nat → Scan
  | 0 => ⟨difference, []⟩
  | count + 1 =>
    let rest := scan memory (a + 1) (b + 1)
      (difference ||| (memory a ^^^ memory b)) count
    ⟨rest.difference, (a, b) :: rest.reads⟩

def result (last : Scan) : BitVec 64 :=
  if last.difference = 0 then 1 else 0

end Discv5.Model.ByteEqual
