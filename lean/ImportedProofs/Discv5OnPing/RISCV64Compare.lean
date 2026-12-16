import ImportedProofs.Discv5OnPing.Visible
import ImportedProofs.Discv5OnPing.RISCV64Outcome

noncomputable section

namespace Discv5.OnPing.RISCV64
open SendMessage (Layout Input Word)
open LeanRV64D LeanRV64D.Functions
open Discv5.RISCV64.LinuxRAM
open Discv5.Bucket.RISCV64 (Placement view)
open Discv5.LogDistance.RISCV64 (Machine)
open Discv5.PacketEncode.RISCV64 (ramView view_word)
open Discv5.Baseline
open PacketEncode (SameBytes)
open Sail.ConcurrencyInterfaceV1
open Discv5.RISCV64.LinkedFetch
open Discv5.NodeAdd.RISCV64 (Kept branchState)
open Discv5.Bucket.RISCV64 (advanceData stackPointer)
open Discv5.LogDistance.RISCV64 (link)

open Discv5.Bucket.RISCV64 (stack pushState savedGpr Access Frame)
open Discv5.LogDistance.RISCV64 (Site)

set_option maxRecDepth 28000
set_option maxHeartbeats 2000000

variable {l : Layout} {i : Input} {r : Request} {code : Address → Prop}
variable {p : Placement} {initial s t : Machine} {base : Address}

open Discv5.Bucket.RISCV64 (slotAddress)
variable {d : Table} {c : SendMessage.RISCV64.Context p l i (Reply.loan l (loan l code))} {k : Input}
    {c' : SendMessage.RISCV64.Context p l k (Reply.loan l (loan l code))} {other v v' : Machine} {e f : Trace}

structure Comparable (table : Table) (c : SendMessage.RISCV64.Context p l i (Reply.loan l (loan l code)))
    (d : SendMessage.RISCV64.Context p l k (Reply.loan l (loan l code))) (initial other : Machine) : Prop where
  choices : SendMessage.PublicChoice i k
  bind : c.bind = d.bind
  start : initial.regs.get? .PC = other.regs.get? .PC
  stack : (stackPointer initial) = (stackPointer other)
  input : Table.Visible (ramView p initial) (ramView p other) l table

theorem local_trace (same : Comparable d c c' initial other) :
    (startTrace base initial) = (startTrace base other) ∧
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

end Discv5.OnPing.RISCV64
