import ImportedProofs.Discv5LookupStart.RISCV64DonePost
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

set_option maxRecDepth 32000
set_option maxHeartbeats 3000000

variable {l : Layout} {i : Input} {book : Directory} {d : SendMessage.Input} {code : Address → Prop}
variable {initial s t : Machine} {p : Placement} {base : Address}
variable {k : Fin 4} {n : Nat} {q : Address}
open LookupAdvance (StateAt Identified lookupArea lookup_inside LookupEdit)

variable {u : Machine}

theorem zero_return {xs} (en : Zero.RISCV64.Entry (MsgFinish.RISCV64.headerLayout p) p.ordinary (childPC base .zero) u)
    (run : Zero.RISCV64.Completed (childPC base .zero) u t xs) : Returned u t := by
  have abi := RISCV64.discv5_zero.equal.abi (MsgFinish.RISCV64.headerLayout p) p.ordinary (childPC base .zero) u t xs en run
  have reg := abi.1.regs
  refine ⟨abi.2,reg .x2 (by decide),?_,Prod.ext (reg .x3 (by decide)) (reg .x4 (by decide))⟩
  intro j hj
  have index : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5 ∨ j = 6 ∨ j = 7 ∨ j = 8 ∨ j = 9 ∨ j = 10 ∨ j = 11 ∨ j = 12 := by omega
  rcases index with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact reg .x1 (by decide)
  · exact reg .x8 (by decide)
  · exact reg .x9 (by decide)
  · exact reg .x18 (by decide)
  · exact reg .x19 (by decide)
  · exact reg .x20 (by decide)
  · exact reg .x21 (by decide)
  · exact reg .x22 (by decide)
  · exact reg .x23 (by decide)
  · exact reg .x24 (by decide)
  · exact reg .x25 (by decide)
  · exact reg .x26 (by decide)
  · exact reg .x27 (by decide)

theorem copy_return {xs} (en : Copy.RISCV64.Entry (MsgFinish.RISCV64.layout p) (childPC base .copy) u)
    (run : Copy.RISCV64.Call (childPC base .copy) u t xs) : Returned u t := by
  have abi := RISCV64.discv5_copy.equal.abi (MsgFinish.RISCV64.layout p) (childPC base .copy) u t xs en run
  have reg := abi.1.protectedRegisters
  refine ⟨abi.2.2,abi.2.1,?_,Prod.ext (reg .x3 (by decide)) (reg .x4 (by decide))⟩
  intro j hj
  have index : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5 ∨ j = 6 ∨ j = 7 ∨ j = 8 ∨ j = 9 ∨ j = 10 ∨ j = 11 ∨ j = 12 := by omega
  rcases index with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact reg .x1 (by decide)
  · exact reg .x8 (by decide)
  · exact reg .x9 (by decide)
  · exact reg .x18 (by decide)
  · exact reg .x19 (by decide)
  · exact reg .x20 (by decide)
  · exact reg .x21 (by decide)
  · exact reg .x22 (by decide)
  · exact reg .x23 (by decide)
  · exact reg .x24 (by decide)
  · exact reg .x25 (by decide)
  · exact reg .x26 (by decide)
  · exact reg .x27 (by decide)

end Discv5.LookupStart.RISCV64
