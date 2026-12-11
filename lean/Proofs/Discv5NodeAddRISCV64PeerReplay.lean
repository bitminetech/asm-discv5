import Proofs.Discv5NodeAddRISCV64PeerContract
import Proofs.Discv5NodeAddRISCV64SafetyReplay

namespace Discv5.NodeAdd.RISCV64

open LeanRV64D Discv5.Baseline
open Discv5.LogDistance.RISCV64 (Machine)
open Discv5.Bucket.RISCV64 (Placement Access)

inductive PeerReplay (p : Placement) (initial : Machine) (base : Address) :
    Machine → List Access → Machine → Prop where
  | done (s : Machine) : PeerReplay p initial base s [] s
  | next {s t u e tail}
      (step : NativeStep base s e t)
      (commute : ∀ peer byte, PeerOutside p initial base peer →
        NativeStep base (patch s peer byte) e (patch t peer byte))
      (rest : PeerReplay p initial base t tail u) : PeerReplay p initial base s (e :: tail) u

theorem PeerReplay.append {p : Placement} {initial s t u : Machine} {base : Address} {front tail : List Access}
    (first : PeerReplay p initial base s front t) (second : PeerReplay p initial base t tail u) :
    PeerReplay p initial base s (front ++ tail) u := by
  induction first with
  | done => exact second
  | next step commute _ ih => exact .next step commute (ih second)

theorem PeerReplay.arbitrary_next {p : Placement} {initial s t u v : Machine} {base : Address}
    {trace prefixTrace : List Access} {event : Access}
    (checked : PeerReplay p initial base s trace t)
    (returned : t.regs.get? .PC = some (continuation initial))
    (prefixRun : Replay base (continuation initial) s prefixTrace u)
    (running : u.regs.get? .PC ≠ some (continuation initial))
    (next : NativeStep base u event v) :
    ∀ peer byte, PeerOutside p initial base peer →
      NativeStep base (patch u peer byte) event (patch v peer byte) := by
  induction checked generalizing u v prefixTrace event with
  | done =>
    cases prefixRun with
    | done => exact (running returned).elim
    | next active => exact (active returned).elim
  | next actual commute tail ih =>
    cases prefixRun with
    | done =>
      have events := actual.event_deterministic next
      have states := actual.retired.deterministic next.retired
      cases events
      cases states
      exact commute
    | next _ observed remaining =>
      have events := actual.event_deterministic observed
      have states := actual.retired.deterministic observed.retired
      cases events
      cases states
      exact ih returned remaining running next

def CertifiedPeerPrefixes : Prop :=
  ∀ (p : Placement) (s : Machine) (base : Address) enr, Entry p s base enr →
    ∃ t trace, SafeReplay p s base s trace t ∧ PeerReplay p s base s trace t ∧
      t.regs.get? .PC = some (continuation s)

theorem commutation_of_certificates (certified : CertifiedPeerPrefixes) : PeerStepsCommute := by
  intro p s u v base enr prefixTrace event entry prefixRun running next
  obtain ⟨t,trace,_,peer,returned⟩ := certified p s base enr entry
  exact peer.arbitrary_next returned prefixRun running next

end Discv5.NodeAdd.RISCV64
