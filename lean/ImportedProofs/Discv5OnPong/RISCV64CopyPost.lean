import ImportedProofs.Discv5OnPong.RISCV64CopyEntry
noncomputable section

namespace Discv5.OnPong.RISCV64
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

theorem copy_return {ys} (entry : Copy.RISCV64.Entry (copyPlacement p) (childPC base .copy) u)
    (run : Copy.RISCV64.Call (childPC base .copy) u t ys) : Returned u t := by
  have abi := RISCV64.discv5_copy.equal.abi (copyPlacement p) (childPC base .copy) u t ys entry run
  obtain ⟨env,sp,pc⟩ := abi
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

theorem copy_post {back fromAddr : Word} {off : Nat} {ys}
    (o : Start p base l i d code initial)
    (call : Handoff p base l code initial s u (childPC base .copy) back)
    (arg : CopyArgs (baseAt l d off) fromAddr n u)
    (mv : Move l d off fromAddr n)
    (entry : Copy.RISCV64.Entry (copyPlacement p) (childPC base .copy) u)
    (run : Copy.RISCV64.Call (childPC base .copy) u t ys) :
    Pinned p base l code initial back t ∧ Edit l d off n (ramView p s) (ramView p t) ∧
    (∀ j < n, (ramView p t).read8 (baseAt l d (off+j)) =
      (ramView p s).read8 (fromAddr+BitVec.ofNat 64 j)) := by
  have v := o.before.valid
  have copied := arg.effect (code := code) mv v o.envelope o.linear.unique entry run
  obtain ⟨keep,edit,bytes⟩ := mv.copied v o.envelope call.setup copied
  exact ⟨call.resume (copy_return entry run) keep,edit,bytes⟩

end Discv5.OnPong.RISCV64
