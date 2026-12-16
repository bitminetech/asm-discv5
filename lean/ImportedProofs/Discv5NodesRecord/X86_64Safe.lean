import ImportedProofs.Discv5NodesRecord.X86_64Static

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

variable {e : Entry l s mode} {g : AdmitLoad l s} {w : WriteLoad d s}

theorem safe_inspect (e : Entry l s mode) (n : Address) :
    Safe l s (inspectTrace l s n) := by
  unfold inspectTrace
  refine (safe_prefix e).append ((safe_length e).append (Safe.append ?_ (safe_total e)))
  split
  · exact safe_long e
  · exact .nil

theorem safe_arrive (e : Entry l s mode) (d : Descriptor l) :
    Safe l s (arriveTrace d s) :=
  (safe_inspect e _).append ((safe_header e).append (safe_handoff e))

theorem safe_gate (e : Entry l s mode) (r : ENRDecode.CheckedRecord) :
    Safe l s (gateTrace l s.rip r) := by
  unfold gateTrace
  split
  · exact (safe_endpointBranch e).append (safe_port e)
  · exact safe_endpointBranch e

theorem safe_scan (e : Entry l s mode) {reads : List Address}
    (range : ∀ a ∈ reads, OnAddNode.Inside (⟨a,2⟩ : Region) l.request ∧ a.toNat % 2 = 0)
    (found : Bool) : Safe l s (scanTrace s.rip reads found) := by
  induction reads with
  | nil => exact safe_countBranch e
  | cons a rest ih =>
    obtain ⟨head,tail⟩ := List.forall_mem_cons.mp range
    rw [scanTrace]
    refine (safe_countBranch e).append ((safe_match e head.1).append ?_)
    split
    · exact .nil
    · exact (safe_retry e).append (ih tail)

theorem DistanceVisit.safe {trace : List LogDistance.X86_64.Access} {reads : List Address}
    (h : DistanceVisit d r q g u t trace reads) (e : Entry l s mode) :
    Safe l s (scanStartTrace s.rip l.request.base ++
      scanTrace s.rip reads (requested q (decodedId r))) := by
  obtain ⟨_,_,_,_,_,_,_,_,_,range,_⟩ := h
  exact (safe_scanStart e).append (safe_scan e range _)

theorem Selection.safe {h : LookupHistory} (run : Selection r w u h t) (e : Entry l s mode) :
    Safe l s (h.wrapper l s) := by
  obtain ⟨_,_,_,chosen⟩ := run
  have basic := ((safe_lookupBranch e).append (safe_find e)).append (safe_findBranch e)
  cases chosen with
  | absent => exact safe_lookupBranch e
  | known => exact basic
  | fresh slot _ _ _ _ _ =>
    exact ((basic.append (safe_emit e)).append (safe_count e slot)).append (safe_insert e)

theorem ForwardRun.safe {h : ForwardHistory} (run : ForwardRun r w u h t) (e : Entry l s mode) :
    Safe l s (h.wrapper l s) := by
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,choice,_⟩ := run
  exact ((((safe_identifier e).append (safe_key e)).append
    (choice.safe e)).append (safe_add e)).append (safe_finish e)

theorem FilterRun.safe {h : FilterHistory} (run : FilterRun r q g w u h t) (e : Entry l s mode) :
    Safe l s (h.wrapper l s q r) := by
  have gate := safe_gate e r
  cases run with
  | port => exact gate.append (safe_finish e)
  | distance _ scan _ =>
    exact gate.append (((safe_distance e).append (scan.safe e)).append (safe_finish e))
  | localId _ scan _ _ =>
    exact gate.append (((((safe_distance e).append (scan.safe e)).append (safe_equal e)).append
      (safe_self e)).append (safe_finish e))
  | accepted _ scan _ _ _ _ forward =>
    exact gate.append (((((safe_distance e).append (scan.safe e)).append (safe_equal e)).append
      (safe_self e)).append (forward.safe e))

theorem Run.safe {history : History l} (run : Run e history t) :
    Safe l s (history.wrapper s e.request) := by
  cases run with
  | bytes => exact (safe_prefix e).append (safe_finish e)
  | large => exact (safe_inspect e _).append (safe_finish e)
  | rejected =>
    exact (((safe_arrive e _).append (safe_invoke e)).append (safe_select e)).append (safe_finish e)
  | checked _ _ _ _ _ _ visit =>
    exact ((((safe_arrive e _).append (safe_invoke e)).append
      (safe_select e)).append (safe_endpoint e)).append (FilterRun.safe visit e)

end Discv5.NodesRecord.X86_64
