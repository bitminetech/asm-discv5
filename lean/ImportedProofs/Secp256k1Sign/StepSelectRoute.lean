import ImportedProofs.Secp256k1Sign.StepRoute

namespace Discv5.Step

inductive Choice where
  | packet | peer | query | change
  deriving DecidableEq, Repr

def Choice.value : Choice → Word
  | .packet => 1
  | .peer => 2
  | .query => 3
  | .change => 5

def Choice.next : Choice → Option Choice
  | .packet => some .peer
  | .peer => some .query
  | .query => some .change
  | .change => none

def Choice.result : Choice → Route
  | .packet => .packet
  | .peer => .peer
  | .query => .query
  | .change => .record

def Choice.bypass (c : Choice) (k : Word) : Bool :=
  if c = .change then decide (5 < k) else decide (k ≠ c.value)

def choices : List Choice := [.packet,.peer,.query,.change]

def checks (k : Word) : List Choice → List Choice
  | [] => []
  | c :: cs => c :: (if c.bypass k then checks k cs else [])

def destination (k : Word) : List Choice → Route
  | [] => .skip
  | c :: cs => if c.bypass k then destination k cs else c.result

inductive Order : Option Choice → List Choice → Prop where
  | nil : Order none []
  | cons {c : Choice} {cs : List Choice} (rest : Order c.next cs) : Order (some c) (c :: cs)

theorem choices_order : Order (some .packet) choices := .cons (.cons (.cons (.cons .nil)))

theorem destination_route (k : Word) : destination k choices = route k := by
  simp [choices,destination,Choice.bypass,Choice.result,Choice.value,route,ne_eq]

end Discv5.Step
