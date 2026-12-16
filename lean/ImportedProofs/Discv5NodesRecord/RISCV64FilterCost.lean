import ImportedProofs.Discv5NodesRecord.RISCV64Admitted

namespace Discv5.NodesRecord.RISCV64
open Discv5.Baseline
open LeanRV64D Discv5.RISCV64.LinuxRAM
open Discv5.LogDistance.RISCV64 (Machine link)
open Discv5.Bucket.RISCV64 (Placement view stack Access OrdinaryWordWrite savedGpr)
open Discv5.NodeAdd.RISCV64 (copyPlacement)
open Discv5.ENRDecode.RISCV64 (Lane LinkedImage Finished Trace decoderBound)
open Crypto.RISCV64 (CPU)

set_option maxRecDepth 16000
set_option maxHeartbeats 1800000

open Discv5.OnAddNode (Target)

open Discv5.OnAddNode.RISCV64 (reader)
open Discv5.ENRDecode (decompressKey verifySignature)
open Discv5.NodeAdd.RISCV64 (endpointPlacement)

variable {l : Layout} {d : Descriptor l} {p : Placement} {base : Address} {s : Machine} {linked : LinkedImage} {u t : Machine} {r : ENRDecode.CheckedRecord} {q : Request}

variable {g : AdmitLoad l p base s} {w : WriteLoad d p base s} {history : FilterHistory}

def FilterHistory.wrapper (l : Layout) (s : Machine) (base : Address) (q : Request) (r : ENRDecode.CheckedRecord)
    (history : FilterHistory) : List Access :=
  gateTrace l base r ++
  match history with
  | .port _ => exitTrace s base
  | .distance _ _ reads => distanceTrace base ++
      (scanStartTrace base l.request.base ++ scanTrace base reads (requested q (decodedId r))) ++ exitTrace s base
  | .localId _ _ reads _ => distanceTrace base ++
      (scanStartTrace base l.request.base ++ scanTrace base reads (requested q (decodedId r))) ++
      equalTrace l base ++ selfTrace base ++ exitTrace s base
  | .accepted _ _ reads _ rest => distanceTrace base ++
      (scanStartTrace base l.request.base ++ scanTrace base reads (requested q (decodedId r))) ++
      equalTrace l base ++ selfTrace base ++ rest.wrapper l s base

theorem ForwardHistory.wrapper_bound (h : ForwardHistory) (l : Layout) (s : Machine) (base : Address) :
    (h.wrapper l s base).length ≤ 100 := by
  unfold ForwardHistory.wrapper
  cases h.lookup <;> apply of_decide_eq_true <;> rfl

theorem PortVisit.bound {events : List ENREndpoint.RISCV64.Observation} (h : PortVisit d r g u t events) :
    events.length ≤ 32 := by
  obtain ⟨_,_,_,count,_⟩ := h
  exact count.trans (by decide)

theorem DistanceVisit.bound {events : List LogDistance.RISCV64.Access} {reads : List Address}
    (h : DistanceVisit d r q g u t events reads) :
    events.length ≤ 315 ∧ (scanStartTrace base l.request.base ++ scanTrace base reads (requested q (decodedId r))).length ≤ 28 := by
  obtain ⟨_,_,_,_,count,_,_,_,steps,_⟩ := h
  exact ⟨count.trans (by decide),steps.trans (by decide)⟩

theorem SelfVisit.bound {events : List Model.ByteEqual.RISCV64.Observation} (h : SelfVisit d r g u t events) :
    events.length ≤ 295 := by
  obtain ⟨_,_,_,_,count,_⟩ := h
  exact Nat.le_trans (Nat.le_of_eq count) (by decide)

def FilterMatch (d : Descriptor l) (p : Placement) (base : Address) (s : Machine)
    (r : ENRDecode.CheckedRecord) (q : Request) (history : FilterHistory) (t : Machine) : Prop :=
  match history.tail with
  | none => Dropped l p s t q
  | some rest => ∃ z, Routed d p base s r q rest.lookup z rest.nodes t

theorem FilterRun.correct (run : FilterRun r q g w u history t)
    (e : FrontLoad d p base s linked) (init : Initial l (reader p s) q) :
    FilterMatch d p base s r q history t ∧ history.nested ≤ 642 + forwardLimit ∧
    (history.wrapper l s base q r).length ≤ 200 := by
  have gateLen : (gateTrace l base r).length ≤ 10 := by
    unfold gateTrace
    split <;> apply of_decide_eq_true <;> rfl
  have exitLen : (exitTrace s base).length ≤ 20 := by apply of_decide_eq_true; rfl
  have distLen : (distanceTrace base).length ≤ 10 := by apply of_decide_eq_true; rfl
  have eqLen : (equalTrace l base).length ≤ 10 := by apply of_decide_eq_true; rfl
  have testLen : (selfTrace base).length ≤ 10 := by apply of_decide_eq_true; rfl
  cases run with
  | port gate exit =>
    have := gate.bound
    refine ⟨exit.correct e,?_,?_⟩ <;>
      simp only [FilterHistory.nested,FilterHistory.wrapper,List.length_append] <;> omega
  | distance gate scan exit =>
    have := gate.bound
    obtain ⟨distLen',scanLen⟩ := scan.bound
    simp only [List.length_append] at scanLen
    refine ⟨exit.correct e,?_,?_⟩ <;>
      simp only [FilterHistory.nested,FilterHistory.wrapper,List.length_append] <;> omega
  | localId gate scan check exit =>
    have := gate.bound
    have eqBound := check.bound
    obtain ⟨distLen',scanLen⟩ := scan.bound
    simp only [List.length_append] at scanLen
    refine ⟨exit.correct e,?_,?_⟩ <;>
      simp only [FilterHistory.nested,FilterHistory.wrapper,List.length_append] <;> omega
  | @accepted b c z t ep dist reads eq rest gate scan check _ _ forward run =>
    have := gate.bound
    have eqBound := check.bound
    obtain ⟨distLen',scanLen⟩ := scan.bound
    simp only [List.length_append] at scanLen
    obtain ⟨bound,finished⟩ := run.correct e init forward
    have localBound := rest.wrapper_bound l s base
    refine ⟨finished,?_,?_⟩ <;>
      simp only [FilterHistory.nested,FilterHistory.wrapper,List.length_append] <;> omega

end Discv5.NodesRecord.RISCV64
