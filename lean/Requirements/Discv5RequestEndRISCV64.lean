import ImportedProofs.Discv5RequestEnd.RISCV64Evidence
noncomputable section

namespace Discv5.RequestEnd.RISCV64
open RequestDispatch
open Reply (upper)
open NodesSend (level nested)
open CandidateInsert (Candidate)
open RequestDispatch.RISCV64
open SendMessage (Layout)
open LeanRV64D LeanRV64D.Functions
open Discv5.Bucket.RISCV64 (Placement view)
open Discv5.LogDistance.RISCV64 (Machine)
open Discv5.PacketEncode.RISCV64 (ramView view_word)
open Discv5.RISCV64.LinuxRAM
open Discv5.Bucket.RISCV64 (savedGpr advanceData)
open Discv5.LogDistance.RISCV64 (link)
open Discv5.Baseline
open PacketEncode.RISCV64 (fixedRegs)

open Sail.ConcurrencyInterfaceV1
open Discv5.RISCV64.LinkedFetch
open Discv5.NodeAdd.RISCV64 (Kept branchState)
open Discv5.Bucket.RISCV64 (stackPointer)

open Discv5.Bucket.RISCV64 (stack pushState savedGpr Access Frame)
open Discv5.LogDistance.RISCV64 (Site)

/-- The caller exclusively owns the request, routing and lookup state,
    transport, action queue, scratch and stack. The request is cleared and
    its slot joins the free list before lookup advancement. Public inputs
    include request purpose, success, time, routing fields and IDs, lookup
    contents, request availability, layout, action geometry and the nested
    transport choices and trace bindings. Keys, private transport fields
    and unused bytes may vary. The host supplies ordinary memory grants,
    executable images and the ISA environment for each reached call.
    Timing is measured over the architectural execution trace. -/
def requirements : Requirements where
  image := Image.riscv64
  reference := ∀ p base l i book d code initial (c : Driver p base l i book d code initial),
    Boundary c → ∀ es v, Execution c es v →
    Outcome l book d code (ramView p initial) (ramView p v) (reference i) ∧ Settlement c es v
  abi := ∀ p base l i book d code initial (c : Driver p base l i book d code initial),
    Boundary c → ∀ es v, Execution c es v → Returned initial v
  memorySafety := Links ∧ (∀ p base l i book d code initial (c : Driver p base l i book d code initial),
    Boundary c → ∀ es v, Execution c es v →
    Protected c es v)
  termination := ∀ p base l i book d code initial (c : Driver p base l i book d code initial),
    Boundary c → (∃ es v, Execution c es v) ∧
    (∀ es v, Execution c es v → es.length ≤ 9 ∧ Budget c (es.map Event.steps).sum)
  concurrency := ∀ p base l i book d code initial (c : Driver p base l i book d code initial),
    Boundary c → ∀ es v, Execution c es v →
    RaceFree c es v
  publicTrace := ∀ p base l i book book' d d' code initial other (c : Driver p base l i book d code initial)
    (c' : Driver p base l i book' d' code other), Boundary c → Boundary c' → Comparable c c' →
    ∀ es fs v w, Execution c es v → Execution c' fs w → es = fs
  disclosure := ∀ p base l i book book' d d' code initial other (c : Driver p base l i book d code initial)
    (c' : Driver p base l i book' d' code other), Boundary c → Boundary c' → Comparable c c' →
    ∀ es fs v w, Execution c es v → Execution c' fs w →
    Releases l i code book book' (ramView p initial) (ramView p other) d d'
      (ramView p v) (ramView p w)
  timing := ∀ p base l i book book' d d' code initial other (c : Driver p base l i book d code initial)
    (c' : Driver p base l i book' d' code other), Boundary c → Boundary c' → Comparable c c' →
    ∀ es fs v w, Execution c es v → Execution c' fs w →
    ∀ cost : List Event → Nat, cost es = cost fs
  effects := ∀ p base l i book d code initial (c : Driver p base l i book d code initial),
    Boundary c → ∀ es v, Execution c es v →
    Settlement c es v

end Discv5.RequestEnd.RISCV64
