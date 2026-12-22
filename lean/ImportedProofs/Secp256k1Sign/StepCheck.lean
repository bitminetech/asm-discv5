import ImportedProofs.Secp256k1Sign.StepDecisions
import ImportedProofs.Secp256k1Sign.StepWalk

namespace Discv5.Step

open RecordBuild.Change (window ReadByte)

set_option maxRecDepth 24000
set_option maxHeartbeats 2600000

variable {m : ReadByte} {a : Word} {b : Stream} {p n : Nat}

variable {stop size kind : Word} {load : Word → Word}

structure KeyInput (m : ReadByte) (a stop : Word) (b : Stream) (p : Nat)
    (q : Word) (len : Nat) : Prop where
  position : q = a+24
  length : len = (word b (p+16)).toNat
  positive : 1 ≤ len
  bound : len ≤ 16
  fits : q.toNat + len ≤ stop.toNat
  data : ∀ i < len, window m q i = Step.key b p i

def Probe.Legal (m : ReadByte) (a stop : Word) (b : Stream) (p : Nat) : Probe → Prop
  | .localResult _ => True
  | .owned q len => KeyInput m a stop b p q len

theorem Item.legal (h : Item m a stop b p n size kind) (view : WordView m load a n) :
    Probe.Legal m a stop b p (probe load a size.toNat kind.toNat) := by
  match kind.toNat with
  | 5 =>
    rw [probe]
    cases eq : inspectEntry load a size.toNat with
    | localResult _ => trivial
    | owned q len =>
      obtain ⟨pos,length,lower,upper,room,data⟩ := h.owned view eq
      exact ⟨pos,length,lower,upper,room,data⟩
  | 0 | 1 | 2 | 3 | 4 | 6 | 7 | 8 | _ + 9 => exact True.intro

structure CheckedItem (m : ReadByte) (a stop : Word) (b : Stream) (p n : Nat)
    (size kind : Word) (result : Probe) : Prop where
  item : Item m a stop b p n size kind
  legal : result.Legal m a stop b p
  valid : result.accepts m = body b p size.toNat kind.toNat

theorem Item.checked (h : Item m a stop b p n size kind) (view : WordView m load a n) :
    CheckedItem m a stop b p n size kind (probe load a size.toNat kind.toNat) :=
  ⟨h,h.legal view,h.body view⟩

theorem CheckedItem.scan {result : Probe} (h : CheckedItem m a stop b p n size kind result) :
    Step.scan b p n =
      if result.accepts m then
        (Step.scan b (p+size.toNat) (n-size.toNat)).map (event b p :: ·)
      else none := by
  rw [h.valid,h.item.scan]

end Discv5.Step
