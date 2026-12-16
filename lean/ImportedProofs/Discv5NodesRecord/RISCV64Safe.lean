import ImportedProofs.Discv5NodesRecord.RISCV64Static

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

variable {e : Entry l p base s linked} {g : AdmitLoad l p base s} {w : WriteLoad d p base s}

theorem safe_loop (e : Entry l p base s linked) (n : Nat) :
    Safe l base (loopTrace base n) := by
  induction n with
  | zero => exact .nil
  | succ n ih => exact (safe_round e).append ih

theorem safe_long (e : Entry l p base s linked) (n : Address) : Safe l base (longTrace base n) :=
  (safe_longStart e).append (safe_loop e _)

theorem safe_inspect (e : Entry l p base s linked) (n : Address) :
    Safe l base (inspectTrace l s base n) := by
  unfold inspectTrace
  refine (safe_prefix e).append ((safe_length e).append (Safe.append ?_ (safe_total e)))
  split
  · exact safe_long e n
  · exact .nil

theorem safe_arrive (e : Entry l p base s linked) (d : Descriptor l) :
    Safe l base (arriveTrace d s base) :=
  (safe_inspect e _).append ((safe_header e).append (safe_handoff e))

theorem safe_gate (e : Entry l p base s linked) (r : ENRDecode.CheckedRecord) :
    Safe l base (gateTrace l base r) := by
  unfold gateTrace
  split
  · exact (safe_endpointBranch e).append (safe_port e)
  · exact safe_endpointBranch e

theorem safe_scan (e : Entry l p base s linked) {reads : List Address}
    (range : ∀ a ∈ reads, OnAddNode.Inside (⟨a,2⟩ : Region) l.request ∧ a.toNat % 2 = 0)
    (found : Bool) : Safe l base (scanTrace base reads found) := by
  induction reads with
  | nil => exact safe_countBranch e
  | cons a rest ih =>
    obtain ⟨head,tail⟩ := List.forall_mem_cons.mp range
    rw [scanTrace]
    refine (safe_countBranch e).append ((safe_match e head.1).append ?_)
    split
    · exact .nil
    · exact (safe_retry e).append (ih tail)

theorem DistanceVisit.safe {trace : List LogDistance.RISCV64.Access} {reads : List Address}
    (h : DistanceVisit d r q g u t trace reads) (e : Entry l p base s linked) :
    Safe l base (scanStartTrace base l.request.base ++
      scanTrace base reads (requested q (decodedId r))) := by
  obtain ⟨_,_,_,_,_,_,_,_,_,range,_⟩ := h
  exact (safe_scanStart e).append (safe_scan e range _)

theorem Selection.safe {h : LookupHistory} (run : Selection r w u h t) (e : Entry l p base s linked) :
    Safe l base (h.wrapper l base) := by
  obtain ⟨_,_,_,chosen⟩ := run
  have basic := ((safe_lookupBranch e).append (safe_find e)).append (safe_findBranch e)
  cases chosen with
  | absent => exact safe_lookupBranch e
  | known => exact basic
  | fresh slot _ _ _ _ _ =>
    exact ((basic.append (safe_emit e)).append (safe_count e slot)).append (safe_insert e)

theorem ForwardRun.safe {h : ForwardHistory} (run : ForwardRun r w u h t) (e : Entry l p base s linked) :
    Safe l base (h.wrapper l s base) := by
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,choice,_⟩ := run
  exact ((((safe_identifier e).append (safe_key e)).append
    (choice.safe e)).append (safe_add e)).append (safe_finish e)

theorem FilterRun.safe {h : FilterHistory} (run : FilterRun r q g w u h t) (e : Entry l p base s linked) :
    Safe l base (h.wrapper l s base q r) := by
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
    Safe l base (history.wrapper s base e.request) := by
  cases run with
  | bytes => exact (safe_prefix e).append (safe_finish e)
  | large => exact (safe_inspect e _).append (safe_finish e)
  | rejected =>
    exact (((safe_arrive e _).append (safe_invoke e)).append (safe_select e)).append (safe_finish e)
  | checked _ _ _ _ _ _ visit =>
    exact ((((safe_arrive e _).append (safe_invoke e)).append
      (safe_select e)).append (safe_endpoint e)).append (FilterRun.safe visit e)

end Discv5.NodesRecord.RISCV64
