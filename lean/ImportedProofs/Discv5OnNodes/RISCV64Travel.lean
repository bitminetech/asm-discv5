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

structure Travel (s t : Machine) : Prop where
  sp : t.regs.get? .x2 = s.regs.get? .x2
  work : t.regs.get? .x26 = s.regs.get? .x26
  fixed : fixedRegs t = fixedRegs s
  live : Known s → Known t
  mem : t.mem = s.mem

theorem Travel.pins {q u : Address} (step : Travel s t)
    (h : Pinned p base l code initial q s) (atPC : t.regs.get? .PC = some u) :
    Pinned p base l code initial u t := by
  refine ⟨atPC,step.sp.trans h.sp,step.work.trans h.work,
    step.fixed.trans h.fixed,step.live h.live,?_⟩
  have viewEq : ramView p t = ramView p s := by unfold ramView view; rw [step.mem]
  rw [viewEq]
  exact h.frame

theorem Travel.data (step : Travel s t) (p : Placement) :
    (ramView p t) = (ramView p s) := by
  unfold ramView view; rw [step.mem]

theorem branch_other (s : Machine) (pc : Address) (r : Register)
    (h : r ≠ .PC) (g : r ≠ .nextPC) :
    (branchState s pc).regs.get? r = s.regs.get? r := by
  unfold branchState
  rw [read_put_other _ _ _ _ h,read_put_other _ _ _ _ g]

theorem branch_pc (s : Machine) (pc : Address) :
    (branchState s pc).regs.get? .PC = some pc := read_put _ _ _

theorem Travel.branch (s : Machine) (pc : Address) : Travel s (branchState s pc) :=
  ⟨branch_other _ _ _ (by decide) (by decide),branch_other _ _ _ (by decide) (by decide),
    Prod.ext (branch_other _ _ _ (by decide) (by decide)) (branch_other _ _ _ (by decide) (by decide)),
    fun h => (h.putReg _ _).putReg _ _,rfl⟩

theorem Travel.advance (s : Machine) (pc : Address) (r : Register) (v : RegisterType r)
    (allowed : r ≠ .x2 ∧ r ≠ .x3 ∧ r ≠ .x4 ∧ r ≠ .x26) :
    Travel s (advanceData s pc r v) :=
  ⟨advance_other _ _ _ _ _ (by decide) (Ne.symm allowed.1) (by decide),
    advance_other _ _ _ _ _ (by decide) (Ne.symm allowed.2.2.2) (by decide),
    Prod.ext (advance_other _ _ _ _ _ (by decide) (Ne.symm allowed.2.1) (by decide))
      (advance_other _ _ _ _ _ (by decide) (Ne.symm allowed.2.2.1) (by decide)),
    fun h => h.advance _ _ _,rfl⟩

theorem Travel.trans {u : Machine} (h : Travel s t) (k : Travel t u) : Travel s u :=
  ⟨k.sp.trans h.sp,k.work.trans h.work,k.fixed.trans h.fixed,fun known => k.live (h.live known),
    k.mem.trans h.mem⟩

end Discv5.OnNodes.RISCV64
