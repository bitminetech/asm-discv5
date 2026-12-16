import ImportedProofs.Discv5NodesRecord.X86_64Admitted

namespace Discv5.NodesRecord.X86_64
open Discv5.Baseline
open X86
open Discv5.NodeAdd.X86_64 (Access continuation Grants Readable Writable Executable Nonvolatile)
open Crypto.X86_64 (platformState)
open Discv5.ENRDecode.X86_64 (LinkLayout Invocation SerialResult Observation instructionBudget)

set_option maxRecDepth 16000
set_option maxHeartbeats 1800000

open Discv5.OnAddNode (Target)

open Discv5.OnAddNode.X86_64 (reader)
open Discv5.ENRDecode (decompressKey verifySignature)

variable {l : Layout} {d : Descriptor l} {s : Cpu} {mode : LinkLayout} {u t : Cpu} {r : ENRDecode.CheckedRecord} {q : Request}

variable {g : AdmitLoad l s} {w : WriteLoad d s} {history : FilterHistory}

def FilterHistory.wrapper (l : Layout) (s : Cpu) (q : Request) (r : ENRDecode.CheckedRecord)
    (history : FilterHistory) : List Access :=
  gateTrace l s.rip r ++
  match history with
  | .port _ => finishTrace s
  | .distance _ _ reads => distanceTrace l s.rip ++
      (scanStartTrace s.rip l.request.base ++ scanTrace s.rip reads (requested q (decodedId r))) ++ finishTrace s
  | .localId _ _ reads _ => distanceTrace l s.rip ++
      (scanStartTrace s.rip l.request.base ++ scanTrace s.rip reads (requested q (decodedId r))) ++
      equalTrace l s.rip ++ selfTrace s.rip ++ finishTrace s
  | .accepted _ _ reads _ rest => distanceTrace l s.rip ++
      (scanStartTrace s.rip l.request.base ++ scanTrace s.rip reads (requested q (decodedId r))) ++
      equalTrace l s.rip ++ selfTrace s.rip ++ rest.wrapper l s

theorem ForwardHistory.wrapper_bound (h : ForwardHistory) (l : Layout) (s : Cpu) :
    (h.wrapper l s).length ≤ 100 := by
  unfold ForwardHistory.wrapper
  cases h.lookup <;> apply of_decide_eq_true <;> rfl

theorem PortVisit.bound {events : List ENREndpoint.X86_64.Observation} (h : PortVisit d r g u t events) :
    events.length ≤ 32 := by
  obtain ⟨_,_,_,count,_⟩ := h
  exact count.trans (by decide)

theorem DistanceVisit.bound {events : List LogDistance.X86_64.Access} {reads : List Address}
    (h : DistanceVisit d r q g u t events reads) :
    events.length ≤ 315 ∧ (scanStartTrace s.rip l.request.base ++ scanTrace s.rip reads (requested q (decodedId r))).length ≤ 28 := by
  obtain ⟨_,_,_,_,count,_,_,_,steps,_⟩ := h
  exact ⟨count.trans (by decide),steps.trans (by decide)⟩

theorem SelfVisit.bound {events : List (Fin 14)} (h : SelfVisit d r g u t events) :
    events.length ≤ 295 := by
  obtain ⟨_,_,_,_,count,_⟩ := h
  exact Nat.le_trans (Nat.le_of_eq count) (by decide)

def FilterMatch (d : Descriptor l) (s : Cpu)
    (r : ENRDecode.CheckedRecord) (q : Request) (history : FilterHistory) (t : Cpu) : Prop :=
  match history.tail with
  | none => Dropped l s t q
  | some rest => ∃ z, Routed d s r q rest.lookup z rest.nodes t

theorem FilterRun.correct (run : FilterRun r q g w u history t)
    (e : FrontLoad d s mode) (init : Initial l (reader s) q) :
    FilterMatch d s r q history t ∧ history.nested ≤ 642 + forwardLimit ∧
    (history.wrapper l s q r).length ≤ 200 := by
  have gateLen : (gateTrace l s.rip r).length ≤ 10 := by
    unfold gateTrace
    split <;> apply of_decide_eq_true <;> rfl
  have exitLen : (finishTrace s).length ≤ 20 := by apply of_decide_eq_true; rfl
  have distLen : (distanceTrace l s.rip).length ≤ 10 := by apply of_decide_eq_true; rfl
  have eqLen : (equalTrace l s.rip).length ≤ 10 := by apply of_decide_eq_true; rfl
  have testLen : (selfTrace s.rip).length ≤ 10 := by apply of_decide_eq_true; rfl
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
    have localBound := rest.wrapper_bound l s
    refine ⟨finished,?_,?_⟩ <;>
      simp only [FilterHistory.nested,FilterHistory.wrapper,List.length_append] <;> omega

end Discv5.NodesRecord.X86_64
