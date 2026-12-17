import ImportedProofs.Discv5RequestsResend.RISCV64Contract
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

set_option maxRecDepth 32000
set_option maxHeartbeats 3000000

variable {l : Layout} {i : Input} {a : Fin 32} {code : Address → Prop}
variable {initial s t : Machine} {p : Placement} {base : Address}
variable {j : Fin 32}

variable {c : Driver p base l i a code initial}

open Discv5.Bucket.RISCV64 (slotAddress)

structure Comparable (c : Driver p base l i a code initial)
    (d : Driver p base l i' a code other) : Prop where
  stack : stackPointer initial = stackPointer other
  flags : ∀ j : Fin 32, marker (ramView p initial) l j.val = marker (ramView p other) l j.val
  nodes : ∀ j, pair (ramView p initial) l j a 0 = pair (ramView p other) l j a 0
  endpoints : ∀ j, pair (ramView p initial) l j a 72 = pair (ramView p other) l j a 72
  encoding : ∀ j : Fin 32, (.message j) ∈ (script l (ramView p initial) a) →
    (wireAt (ramView p initial) l j.val).kind = (wireAt (ramView p other) l j.val).kind ∧
    (wireAt (ramView p initial) l j.val).sequence = (wireAt (ramView p other) l j.val).sequence ∧
    (wireAt (ramView p initial) l j.val).distances = (wireAt (ramView p other) l j.val).distances
  choices : ∀ j : Fin 32, (.send j) ∈ (script l (ramView p initial) a) →
    SendMessage.PublicChoice ((issue l (ramView p initial) a i j).input) ((issue l (ramView p other) a i' j).input) ∧ (c j).bind = (d j).bind

variable {i' : Input} {other s' t' : Machine}
variable {d : Driver p base l i' a code other}

theorem Comparable.order (same : Comparable c d) :
    (script l (ramView p initial) a) = (script l (ramView p other) a) := by
  have one (j : Fin 32) : visit l (ramView p initial) a j = visit l (ramView p other) a j := by
    rw [visit,visit,same.flags j,same.nodes j,same.endpoints j]
  have go (n : Nat) : visits l (ramView p initial) a n = visits l (ramView p other) a n := by
    induction n with
    | zero => rfl
    | succ n ih =>
      rw [visits,visits,ih]
      split
      · rw [one]
      · rfl
  rw [script,script,go]

theorem local_trace (same : Comparable c d) :
    (startTrace base initial l) = (startTrace base other l) ∧
    (exitTrace initial base) = (exitTrace other base) := by
  have ptr := same.stack
  have saved (n : Nat) : spillTrace initial base n = spillTrace other base n := by
    induction n with
    | zero => rfl
    | succ n ih =>
      rw [spillTrace,spillTrace]
      split
      · rw [ih,slotAddress,slotAddress,stack,stack,ptr]
      · exact ih
  refine ⟨?_,?_⟩
  · rw [startTrace,startTrace,saved]; rfl
  · simp only [exitTrace,restoreTrace,slotAddress,stack,ptr]


end Discv5.RequestsResend.RISCV64
