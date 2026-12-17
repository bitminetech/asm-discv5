import ImportedProofs.Discv5RequestsResend.RISCV64Evidence
noncomputable section

namespace Discv5.RequestsResend.RISCV64
open RequestDispatch
open Reply (upper)
open RequestDispatch.RISCV64
open SendMessage (Layout Input Word)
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

/-- The caller supplies a source slot and valid request counts.
    Slot flags, node and endpoint comparisons are public. Resend visits
    every other active matching request in table order. The caller owns the table, queue,
    scratch, and send state. The loader supplies code and access grants.
    Encoding choices and the send trace parameters are public. Request
    IDs, keys, randomness and unspecified storage may vary. The caller
    controls invocation and the use of the resulting encrypted actions. -/
def requirements : Requirements where
  image := Image.riscv64
  reference := ∀ p base l i a code initial (c : Driver p base l i a code initial),
    Boundary c → ∀ es v, Execution c es v →
    ResultState l i a code p initial v ∧ Settlement c es v
  abi := ∀ p base l i a code initial (c : Driver p base l i a code initial),
    Boundary c → ∀ es v, Execution c es v → Returned initial v
  memorySafety := Links ∧ (∀ p base l i a code initial (c : Driver p base l i a code initial),
    Boundary c → ∀ es v, Execution c es v →
    Protected c es v)
  termination := ∀ p base l i a code initial (c : Driver p base l i a code initial),
    Boundary c → (∃ es v, Execution c es v) ∧
    (∀ es v, Execution c es v → es.length ≤ 354 ∧ Budget c (es.map Event.steps).sum)
  concurrency := ∀ p base l i a code initial (c : Driver p base l i a code initial),
    Boundary c → ∀ es v, Execution c es v →
    RaceFree c es v
  publicTrace := ∀ p base l i i' a code initial other (c : Driver p base l i a code initial)
    (d : Driver p base l i' a code other), Boundary c → Boundary d → Comparable c d →
    ∀ es fs v w, Execution c es v → Execution d fs w → es = fs
  disclosure := ∀ p base l i i' a code initial other (c : Driver p base l i a code initial)
    (d : Driver p base l i' a code other), Boundary c → Boundary d → Comparable c d →
    ∀ es fs v w, Execution c es v → Execution d fs w →
    Releases l code (reference (ramView p initial) l i (record l a.val).base)
      (reference (ramView p other) l i' (record l a.val).base) (ramView p initial) (ramView p other) (ramView p v) (ramView p w)
  timing := ∀ p base l i i' a code initial other (c : Driver p base l i a code initial)
    (d : Driver p base l i' a code other), Boundary c → Boundary d → Comparable c d →
    ∀ es fs v w, Execution c es v → Execution d fs w →
    ∀ cost : List Event → Nat, cost es = cost fs
  effects := ∀ p base l i a code initial (c : Driver p base l i a code initial),
    Boundary c → ∀ es v, Execution c es v →
    Settlement c es v

end Discv5.RequestsResend.RISCV64
