import ImportedProofs.Secp256k1Sign.StepEntryProbe

namespace Discv5.Step

open RecordBuild.Change (window ReadByte)

set_option maxRecDepth 24000
set_option maxHeartbeats 2600000

variable {m : ReadByte} {a : Word} {b : Stream} {p n : Nat}

variable {size kind stop : Word} {load : Word → Word}

def probe (load : Word → Word) (a : Word) (n : Nat) : Nat → Probe
  | 1 => .localResult (56 ≤ n && (load (a+48)).toNat ≤ 1280 &&
      (load (a+48)).toNat ≤ n-56 && familyAt load a)
  | 2 => .localResult (24 ≤ n && (load (a+16)).toNat ≤ n-24)
  | 3 => .localResult (48 ≤ n)
  | 4 => .localResult (48 ≤ n && familyAt load a && (load (a+16)).toNat < 65536)
  | 5 => inspectEntry load a n
  | 6 => .localResult (56 ≤ n)
  | 7 | 8 => .localResult (24 ≤ n)
  | _ => .localResult false

theorem Item.body (h : Item m a stop b p n size kind) (view : WordView m load a n) :
    (probe load a size.toNat kind.toNat).accepts m = Step.body b p size.toNat kind.toNat := by
  have len (fits : 24 ≤ size.toNat) : load (a+16) = word b (p+16) :=
    h.read view 16 fits (by decide)
  match kind.toNat with
  | 1 =>
    by_cases fits : 56 ≤ size.toNat
    · have packet : load (a+48) = word b (p+48) := h.read view 48 fits (by decide)
      rw [probe,Probe.accepts,Step.body,packet,h.family view (by omega)]
    · simp [probe,Probe.accepts,Step.body,fits]
  | 2 =>
    by_cases fits : 24 ≤ size.toNat
    · rw [probe,Probe.accepts,Step.body,len fits]
    · simp [probe,Probe.accepts,Step.body,fits]
  | 4 =>
    by_cases fits : 48 ≤ size.toNat
    · rw [probe,Probe.accepts,Step.body,len (by omega),h.family view (by omega)]
    · simp [probe,Probe.accepts,Step.body,fits]
  | 5 => exact h.entry view
  | 0 | 3 | 6 | 7 | 8 | _ + 9 => rfl

theorem Item.result (h : Item m a stop b p n size kind) (view : WordView m load a n) :
    Step.scan b p n =
      if (probe load a size.toNat kind.toNat).accepts m then
        (Step.scan b (p+size.toNat) (n-size.toNat)).map (event b p :: ·)
      else none := by
  rw [h.body view,h.scan]

end Discv5.Step
