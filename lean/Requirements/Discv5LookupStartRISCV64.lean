import ImportedProofs.Discv5LookupStart.RISCV64Evidence
noncomputable section

namespace Discv5.LookupStart.RISCV64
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

/-- The caller owns the lookup and request slots, transport state,
    scratch, action buffer and stack. The target source is a stable
    32-byte input. Slot occupancy, node records used for seeding, the
    target and local identifiers, request availability, action geometry,
    transport choices and trace bindings are public. Transport secrets
    and unused storage can vary. The full path may emit a completion.
    The first vacant slot is otherwise seeded before the first advance.
    Timing is measured over the architectural execution trace. -/
def requirements : Requirements where
  image := Image.riscv64
  reference := ∀ p base l i book d code initial (c : Driver p base l i book d code initial),
    Boundary c → ∀ es v, Execution c es v →
    Outcome l i book d code (ramView p initial) (ramView p v) (reference i) ∧ Settlement c es v
  abi := ∀ p base l i book d code initial (c : Driver p base l i book d code initial),
    Boundary c → ∀ es v, Execution c es v → Returned initial v
  memorySafety := Links ∧ (∀ p base l i book d code initial (c : Driver p base l i book d code initial),
    Boundary c → ∀ es v, Execution c es v →
    Protected c es v)
  termination := ∀ p base l i book d code initial (c : Driver p base l i book d code initial),
    Boundary c → (∃ es v, Execution c es v) ∧
    (∀ es v, Execution c es v → es.length ≤ 1339 ∧ Budget c (es.map Event.steps).sum)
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

end Discv5.LookupStart.RISCV64
