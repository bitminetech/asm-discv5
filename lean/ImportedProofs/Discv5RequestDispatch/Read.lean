import ImportedProofs.Discv5RequestDispatch.Wire

namespace Discv5.RequestDispatch
open SendMessage (Word Layout)
open Arm64 (Memory)

def pairAt (m : Memory) (a : Word) : BitVec 16 := m.read8 (a+1) ++ m.read8 a

def tableAt (m : Memory) (q : Word) :=
  (List.range (m.read8 (q+136)).toNat).map fun j => pairAt m (q+BitVec.ofNat 64 (140+2*j))

def readSlot (m : Memory) (l : Layout) (q : Word) : Wire :=
  ⟨m.read64 (q+104),m.read8 (q+125),m.read64 (l.state+104),tableAt m q⟩

theorem readSlot_valid {m : Memory} {l : Layout} {q : Word}
    (fit : m.read8 (q+125) ≠ 1 → (m.read8 (q+136)).toNat ≤ 3) : (readSlot m l q).Valid := by
  unfold Wire.Valid readSlot tableAt
  simp only [List.length_map,List.length_range]
  exact fit

end Discv5.RequestDispatch
