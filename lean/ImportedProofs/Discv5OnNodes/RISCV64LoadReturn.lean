import ImportedProofs.Discv5OnNodes.RISCV64Load
noncomputable section

namespace Discv5.OnNodes.RISCV64
open OnPong (Bounds top own borrow reserve outer Setup SaveFrame Below in_word offset_record
  Query shape Decoded hdr records header_in field number width readId counts scratch_size)
open RequestDispatch
open SendMessage (Layout Word)
open PacketEncode (SameBytes)
open LookupAdvance (Unchanged)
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

variable {l : Layout} {i : Input} {d : SendMessage.Input} {code : Address → Prop}
variable {initial s t : Machine} {p : Placement} {base : Address}
variable {n j : Nat} {q : Address}

variable {u : Machine}

theorem load_return {ys} (entry : LoadBE.RISCV64.Entry (view p s) s (childPC base .load_be) 8)
    (run : LoadBE.RISCV64.Completed (childPC base .load_be) s t ys) : Returned s t := by
  obtain ⟨pc,sp,_,env⟩ := RISCV64.discv5_load_be.equal.abi (view p s) s (childPC base .load_be) 8 t ys entry run
  refine ⟨pc,sp,?_,Prod.ext (env.protectedRegisters .x3 rfl) (env.protectedRegisters .x4 rfl)⟩
  intro i hi
  have cases' : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 ∨ i = 8 ∨ i = 9 ∨ i = 10 ∨ i = 11 ∨ i = 12 := by omega
  rcases cases' with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact env.protectedRegisters .x1 rfl
  · exact env.protectedRegisters .x8 rfl
  · exact env.protectedRegisters .x9 rfl
  · exact env.protectedRegisters .x18 rfl
  · exact env.protectedRegisters .x19 rfl
  · exact env.protectedRegisters .x20 rfl
  · exact env.protectedRegisters .x21 rfl
  · exact env.protectedRegisters .x22 rfl
  · exact env.protectedRegisters .x23 rfl
  · exact env.protectedRegisters .x24 rfl
  · exact env.protectedRegisters .x25 rfl
  · exact env.protectedRegisters .x26 rfl
  · exact env.protectedRegisters .x27 rfl

end Discv5.OnNodes.RISCV64
