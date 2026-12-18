import ImportedProofs.Discv5HandleMessage.RISCV64Schedule

namespace Discv5.HandleMessage.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM Discv5.RISCV64.LinkedFetch
open Discv5.LogDistance.RISCV64 (Machine Site Encoding link)
open Discv5.Bucket.RISCV64 (Placement view stack stackPointer savedGpr Stable Access observe Frame)
open Discv5.NodeAdd.RISCV64 (Kept volatile branchState)
open Discv5.SetEndpoint.RISCV64 (decodeGPR branchTaken)
open Discv5.Bucket.RISCV64 (advanceData)

set_option maxRecDepth 38000
set_option maxHeartbeats 480000

open SendMessage (Layout Word)
open PacketEncode.RISCV64 (ramView view_word)

variable {l : Layout} {plaintext body : ByteArray} {offset : Nat} {tag : UInt8}
variable {p : Placement} {base stop : Address} {s : Machine}


open Discv5.Bucket.RISCV64 (slotAddress)
variable {initial : Machine}
variable {other : Machine}

theorem edge_trace (base : Address) (ptr : stackPointer initial = stackPointer other) :
    prologue base initial = prologue base other ∧
    exitTrace initial base = exitTrace other base := by
  have saved (n : Nat) : spillTrace initial base n = spillTrace other base n := by
    induction n with
    | zero => rfl
    | succ n ih =>
      rw [spillTrace,spillTrace]
      split
      · rw [ih,slotAddress,slotAddress,stack,stack,ptr]
      · exact ih
  refine ⟨?_,?_⟩
  · rw [prologue,prologue,saved]; rfl
  · simp only [exitTrace,restoreTrace,slotAddress,stack,ptr]

theorem visible_wrapper (base : Address) (ptr : stackPointer initial = stackPointer other)
    (l : Layout) (offset : Nat) (decision : Decision) :
    wrapper base initial l offset decision = wrapper base other l offset decision := by
  obtain ⟨enter,exit⟩ := edge_trace base ptr
  unfold wrapper
  split <;> simp only [shortTrace,enter,exit]

end Discv5.HandleMessage.RISCV64
