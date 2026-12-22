import ImportedProofs.Secp256k1Sign.StepBody

namespace Discv5.Step

open RecordBuild.Change (window ReadByte)

set_option maxRecDepth 24000
set_option maxHeartbeats 2600000

variable {m : ReadByte} {a : Word} {b : Stream} {p n : Nat}

inductive Tag where
  | datagram | addNode | lookup | endpoint | entry | opened
  deriving DecidableEq, Repr

def Tag.value : Tag → Word
  | .datagram => 1
  | .addNode => 2
  | .lookup => 3
  | .endpoint => 4
  | .entry => 5
  | .opened => 6

def Tag.next : Tag → Option Tag
  | .datagram => some .addNode
  | .addNode => some .lookup
  | .lookup => some .endpoint
  | .endpoint => some .entry
  | .entry => some .opened
  | .opened => none

def tags : List Tag := [.datagram,.addNode,.lookup,.endpoint,.entry,.opened]

def testedTags (kind : Word) : List Tag → List Tag
  | [] => []
  | t :: rest => t :: if kind = t.value then [] else testedTags kind rest

def picked (kind : Word) : List Tag → Option Tag
  | [] => none
  | t :: rest => if kind = t.value then some t else picked kind rest

inductive Ordered : Option Tag → List Tag → Prop where
  | nil : Ordered none []
  | cons {t : Tag} {ts : List Tag} (tail : Ordered t.next ts) : Ordered (some t) (t :: ts)

theorem ordered : Ordered (some .datagram) tags :=
  .cons (.cons (.cons (.cons (.cons (.cons .nil)))))

theorem picked_value {kind : Word} {t : Tag} {ts : List Tag} (h : picked kind ts = some t) :
    kind = t.value := by
  induction ts with
  | nil => contradiction
  | cons a ts ih =>
    rw [picked] at h
    split at h
    · cases h; assumption
    · exact ih h

theorem picked_other {kind : Word} (h : picked kind tags = none) :
    kind.toNat = 0 ∨ 7 ≤ kind.toNat := by
  simp only [tags,picked,Tag.value] at h
  split_ifs at h
  bv_omega

theorem other_probe {kind : Word} (h : picked kind tags = none)
    (load : Word → Word) (addr : Word) (n : Nat) :
    probe load addr n kind.toNat =
      .localResult (7 ≤ kind.toNat && kind.toNat ≤ 8 && 24 ≤ n) := by
  have cut := picked_other h
  match k : kind.toNat with
  | 0 | 7 | 8 => rfl
  | 1 | 2 | 3 | 4 | 5 | 6 => omega
  | j + 9 =>
    have large : ¬j + 9 ≤ 8 := by omega
    simp [probe,large]

end Discv5.Step
