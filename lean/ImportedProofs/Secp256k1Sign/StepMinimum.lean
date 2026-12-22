import ImportedProofs.Secp256k1Sign.StepTag

namespace Discv5.Step

open RecordBuild.Change (window ReadByte)

set_option maxRecDepth 24000
set_option maxHeartbeats 2600000

variable {m : ReadByte} {a : Word} {b : Stream} {p n : Nat}

def Tag.minimum : Tag → Nat
  | .datagram | .opened => 56
  | .addNode => 24
  | .lookup | .entry | .endpoint => 48

def Tag.fields (load : Word → Word) (a : Word) (n : Nat) : Tag → Probe
  | .datagram => .localResult ((load (a+48)).toNat ≤ 1280 &&
      (load (a+48)).toNat ≤ n-56 && familyAt load a)
  | .addNode => .localResult ((load (a+16)).toNat ≤ n-24)
  | .lookup | .opened => .localResult true
  | .endpoint => .localResult (familyAt load a && (load (a+16)).toNat < 65536)
  | .entry => inspectEntry load a n

theorem Tag.check (t : Tag) (load : Word → Word) (a size : Word) :
    probe load a size.toNat t.value.toNat =
    if size.toNat < t.minimum then .localResult false else t.fields load a size.toNat := by
  by_cases small : size.toNat < t.minimum
  · rw [if_pos small]
    have no := Nat.not_le.mpr small
    cases t <;> simp only [minimum] at small no <;>
      simp [value,probe,inspectEntry,no,small]
  · rw [if_neg small]
    have yes := Nat.le_of_not_lt small
    cases t <;> simp only [minimum] at yes <;> simp [value,probe,fields,yes]

theorem selected_probe {t : Tag} {kind : Word} (pick : picked kind tags = some t)
    (load : Word → Word) (a size : Word) :
    probe load a size.toNat kind.toNat =
    if size.toNat < t.minimum then .localResult false else t.fields load a size.toNat := by
  rw [picked_value pick,t.check]

theorem minimum_fits (t : Tag) : t.minimum < 2^12 := by cases t <;> decide

end Discv5.Step
