import ImportedProofs.Secp256k1Sign.StepCheck

namespace Discv5.Step

open RecordBuild.Change (ReadByte)

def Probe.calls : Probe → Bool
  | .owned _ _ => true
  | .localResult _ => false

def checkName (b : Stream) (p n : Nat) : Bool :=
  match head b p n with
  | .item size kind =>
    if kind.toNat = 5 then
      (inspectEntry (fun a => word b (p+a.toNat)) 0 size.toNat).calls
    else false
  | _ => false

theorem Item.checkName_eq {m : ReadByte} {a stop size kind : Word}
    {b : Stream} {p n : Nat} {load : Word → Word}
    (h : Item m a stop b p n size kind) (view : WordView m load a n)
    (tag : head b p n = .item size kind) :
    checkName b p n = (probe load a size.toNat kind.toNat).calls := by
  simp only [checkName,tag]
  generalize kind.toNat = k
  match k with
  | 5 =>
    simp only [if_true,probe,inspectEntry]
    by_cases short : size.toNat < 48
    · rw [if_pos short,if_pos short]
    have key : load (a+16) = word b (p+16) := h.read view 16 (by omega) (by decide)
    have value : load (a+40) = word b (p+40) := h.read view 40 (by omega) (by decide)
    simp only [key,value,show (0+16 : Word).toNat = 16 from rfl,
      show (0+40 : Word).toNat = 40 from rfl,if_neg short]
    split <;> first | rfl | (split <;> rfl)
  | 0 | 1 | 2 | 3 | 4 | 6 | 7 | 8 => rfl
  | k + 9 => rw [if_neg (by omega)]; rfl

end Discv5.Step
