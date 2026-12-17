import ImportedProofs.Discv5OnFindNode.RISCV64Item
import ImportedProofs.Discv5OnFindNode.RISCV64Distance
noncomputable section

namespace Discv5.OnFindNode.RISCV64
open RequestDispatch
open SendMessage (Layout Word)
open PacketEncode (SameBytes)
open NodesPack (Unchanged)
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

theorem field_abi {d : Query} {xs} (checked : Equal Discv5.Requirements.MsgField.RISCV64.requirements)
    (entry : Discv5.Requirements.MsgField.RISCV64.Entry (view p s) s (shape d)) (run : Discv5.Requirements.MsgField.RISCV64.Completed s t xs) :
    Returned s t ∧ t.mem = s.mem := by
  obtain ⟨pc,h⟩ := checked.abi (view p s) s (shape d) t xs entry run
  refine ⟨⟨pc,h.registers .x2 (by decide),?_,?_⟩,h.memory⟩
  · intro j hj
    have cases' : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5 ∨ j = 6 ∨ j = 7 ∨ j = 8 ∨ j = 9 ∨ j = 10 ∨ j = 11 ∨ j = 12 := by omega
    rcases cases' with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · exact h.registers .x1 (by decide)
    · exact h.registers .x8 (by decide)
    · exact h.registers .x9 (by decide)
    · exact h.registers .x18 (by decide)
    · exact h.registers .x19 (by decide)
    · exact h.registers .x20 (by decide)
    · exact h.registers .x21 (by decide)
    · exact h.registers .x22 (by decide)
    · exact h.registers .x23 (by decide)
    · exact h.registers .x24 (by decide)
    · exact h.registers .x25 (by decide)
    · exact h.registers .x26 (by decide)
    · exact h.registers .x27 (by decide)
  · exact Prod.ext (h.registers .x3 (by decide)) (h.registers .x4 (by decide))

theorem item_abi {xs} (checked : Equal ItemUInt.RISCV64.requirements)
    (entry : ItemUInt.RISCV64.Entry (ReqidOut.RISCV64.layout p) s (childPC base .item_uint))
    (run : ItemUInt.RISCV64.Completed (ReqidOut.RISCV64.layout p) (childPC base .item_uint) s t xs) :
    Returned s t ∧ t.mem = s.mem := by
  obtain ⟨pc,sp,_,h⟩ := checked.abi (ReqidOut.RISCV64.layout p) s (childPC base .item_uint) t xs entry run
  refine ⟨⟨pc,sp,?_,?_⟩,h.memory⟩
  · intro j hj
    have cases' : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5 ∨ j = 6 ∨ j = 7 ∨ j = 8 ∨ j = 9 ∨ j = 10 ∨ j = 11 ∨ j = 12 := by omega
    rcases cases' with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · exact h.protectedRegisters .x1 (by decide)
    · exact h.protectedRegisters .x8 (by decide)
    · exact h.protectedRegisters .x9 (by decide)
    · exact h.protectedRegisters .x18 (by decide)
    · exact h.protectedRegisters .x19 (by decide)
    · exact h.protectedRegisters .x20 (by decide)
    · exact h.protectedRegisters .x21 (by decide)
    · exact h.protectedRegisters .x22 (by decide)
    · exact h.protectedRegisters .x23 (by decide)
    · exact h.protectedRegisters .x24 (by decide)
    · exact h.protectedRegisters .x25 (by decide)
    · exact h.protectedRegisters .x26 (by decide)
    · exact h.protectedRegisters .x27 (by decide)
  · exact Prod.ext (h.protectedRegisters .x3 (by decide)) (h.protectedRegisters .x4 (by decide))

theorem distance_abi {xs} (checked : Equal LogDistance.RISCV64.requirements)
    (entry : LogDistance.RISCV64.Entry (view p s) s (childPC base .log_distance)) (run : LogDistance.RISCV64.Completed (childPC base .log_distance) s t xs) :
    Returned s t ∧ t.mem = s.mem := by
  obtain ⟨pc,sp,_,h⟩ := checked.abi (view p s) s (childPC base .log_distance) t xs entry run
  refine ⟨⟨pc,sp,?_,?_⟩,h.memory⟩
  · intro j hj
    have cases' : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5 ∨ j = 6 ∨ j = 7 ∨ j = 8 ∨ j = 9 ∨ j = 10 ∨ j = 11 ∨ j = 12 := by omega
    rcases cases' with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · exact h.protectedRegisters .x1 (by decide)
    · exact h.protectedRegisters .x8 (by decide)
    · exact h.protectedRegisters .x9 (by decide)
    · exact h.protectedRegisters .x18 (by decide)
    · exact h.protectedRegisters .x19 (by decide)
    · exact h.protectedRegisters .x20 (by decide)
    · exact h.protectedRegisters .x21 (by decide)
    · exact h.protectedRegisters .x22 (by decide)
    · exact h.protectedRegisters .x23 (by decide)
    · exact h.protectedRegisters .x24 (by decide)
    · exact h.protectedRegisters .x25 (by decide)
    · exact h.protectedRegisters .x26 (by decide)
    · exact h.protectedRegisters .x27 (by decide)
  · exact Prod.ext (h.protectedRegisters .x3 (by decide)) (h.protectedRegisters .x4 (by decide))

end Discv5.OnFindNode.RISCV64
