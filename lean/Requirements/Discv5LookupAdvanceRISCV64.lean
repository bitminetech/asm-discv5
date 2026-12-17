import ImportedProofs.Discv5LookupAdvance.RISCV64Evidence
noncomputable section

namespace Discv5.LookupAdvance.RISCV64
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

/-- The caller owns the lookup, request slots, transport state, scratch
    and action buffer. The active flag, target and candidate identifiers,
    order and flags, available slots, completion count, buffer geometry,
    message encoding choices and transport trace parameters are public.
    Keys, request counters, randomness and unused storage may vary. The
    caller controls preparation, invocation and use of returned data.
    The only publications are the requested transport actions and the
    final lookup record. Timing here concerns the architectural trace. -/
def requirements : Requirements where
  image := Image.riscv64
  reference := ∀ p base l i peers d code initial (c : Driver p base l i peers d code initial),
    Boundary c → ∀ es v, Execution c es v →
    Outcome l i peers d code (ramView p initial) (ramView p v) (reference i) ∧ Settlement c es v
  abi := ∀ p base l i peers d code initial (c : Driver p base l i peers d code initial),
    Boundary c → ∀ es v, Execution c es v → Returned initial v
  memorySafety := Links ∧ (∀ p base l i peers d code initial (c : Driver p base l i peers d code initial),
    Boundary c → ∀ es v, Execution c es v →
    Protected c es v)
  termination := ∀ p base l i peers d code initial (c : Driver p base l i peers d code initial),
    Boundary c → (∃ es v, Execution c es v) ∧
    (∀ es v, Execution c es v → es.length ≤ 119 ∧ Budget c (es.map Event.steps).sum)
  concurrency := ∀ p base l i peers d code initial (c : Driver p base l i peers d code initial),
    Boundary c → ∀ es v, Execution c es v →
    RaceFree c es v
  publicTrace := ∀ p base l i peers peers' d d' code initial other (c : Driver p base l i peers d code initial)
    (c' : Driver p base l i peers' d' code other), Boundary c → Boundary c' → Comparable c c' →
    ∀ es fs v w, Execution c es v → Execution c' fs w → es = fs
  disclosure := ∀ p base l i peers peers' d d' code initial other (c : Driver p base l i peers d code initial)
    (c' : Driver p base l i peers' d' code other), Boundary c → Boundary c' → Comparable c c' →
    ∀ es fs v w, Execution c es v → Execution c' fs w →
    Releases l i code peers peers' (ramView p initial) (ramView p other) d d'
      (route i) (ramView p initial) (ramView p other) (ramView p v) (ramView p w)
  timing := ∀ p base l i peers peers' d d' code initial other (c : Driver p base l i peers d code initial)
    (c' : Driver p base l i peers' d' code other), Boundary c → Boundary c' → Comparable c c' →
    ∀ es fs v w, Execution c es v → Execution c' fs w →
    ∀ cost : List Event → Nat, cost es = cost fs
  effects := ∀ p base l i peers d code initial (c : Driver p base l i peers d code initial),
    Boundary c → ∀ es v, Execution c es v →
    Settlement c es v

end Discv5.LookupAdvance.RISCV64
