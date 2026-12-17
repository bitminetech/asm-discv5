import ImportedProofs.Discv5RequestStart.RISCV64Contract
noncomputable section

namespace Discv5.RequestStart.RISCV64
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

variable {l : Layout} {i : Input} {a : Args} {code : Address → Prop}
variable {initial s t : Machine} {p : Placement} {base : Address}
variable {j : Fin 32}

variable {c : Driver p base l i a code initial}

open Discv5.Bucket.RISCV64 (slotAddress)

structure Comparable (c : Driver p base l i a code initial)
    (d : Driver p base l i' a code other) : Prop where
  stack : stackPointer initial = stackPointer other
  first : vacant l (ramView p initial) = vacant l (ramView p other)
  encoding : ∀ j : Fin 32, (.message j) ∈ (script l (ramView p initial)) →
    (message l a (ramView p initial)).kind = (message l a (ramView p other)).kind ∧
    (message l a (ramView p initial)).sequence = (message l a (ramView p other)).sequence ∧
    (message l a (ramView p initial)).distances = (message l a (ramView p other)).distances
  choices : ∀ j : Fin 32, (.send j) ∈ (script l (ramView p initial)) →
    SendMessage.PublicChoice (packet l a i (ramView p initial)) (packet l a i' (ramView p other)) ∧ (c j).bind = (d j).bind

variable {i' : Input} {other s' t' : Machine}
variable {d : Driver p base l i' a code other}

theorem Comparable.order (same : Comparable c d) :
    (script l (ramView p initial)) = (script l (ramView p other)) := by
  rw [script,script,same.first]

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


end Discv5.RequestStart.RISCV64
