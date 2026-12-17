import ImportedProofs.Discv5RequestStart.RISCV64Exit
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

structure ResultState (l : Layout) (i : Input) (a : Args) (code : Address → Prop)
    (p : Placement) (initial t : Machine) : Prop where
  abi : Returned initial t
  value : t.regs.get? .x10 = some (reference l a i (ramView p initial)).address
  effect : Outcome l a i code (ramView p initial) (ramView p t)

theorem full_exit (o : Start p base l i a code initial)
    (h : Pinned p base l a code initial 32 (sitePC base 29) s)
    (guard : Guard p base initial s)
    (access : ExitPlatform p initial (full base s) base) :
    ∃ v, BodyReplay base (link initial) s (fullTrace base ++ exitTrace initial base) v ∧ (ramView p v) = (ramView p s) ∧
      Returned initial v ∧ v.regs.get? .x10 = some 0 := by
  have path := (full_run guard h.pc).1
  have ep : Epilogue base l initial (full base s) := by
    refine ⟨read_put _ _ _,?_,Eq.trans ?_ h.fixed⟩
    · simp only [full,branchState,advanceData]
      repeat rw [read_put_other _ _ _ _ (by decide)]
      exact h.sp
    · unfold fixedRegs
      apply Prod.ext <;> simp only [full,branchState,advanceData] <;>
        (repeat rw [read_put_other _ _ _ _ (by decide)])
  obtain ⟨v,run,mem,abi,res⟩ := leave o ep ⟨o.space.upper_valid,h.frame.saved⟩ access
  have unchanged : (ramView p v) = (ramView p s) := by
    change v.mem = s.mem at mem
    unfold ramView view; rw [mem]
  refine ⟨v,path.append run,unchanged,abi,res.trans ?_⟩
  simp only [full,branchState,advanceData]
  repeat rw [read_put_other _ _ _ _ (by decide)]
  rw [read_put]

theorem found_exit (o : Start p base l i a code initial)
    (h : Pinned p base l a code initial j.val (sitePC base 68) s)
    (guard : Guard p base initial s)
    (access : ExitPlatform p initial (found base (record l j.val).base s) base) :
    ∃ v, BodyReplay base (link initial) s ([mark base 68] ++ exitTrace initial base) v ∧ (ramView p v) = (ramView p s) ∧
      Returned initial v ∧ v.regs.get? .x10 = some (record l j.val).base := by
  have path := (found_run (guard s (.refl s) rfl) h.pc h.slot).1
  have ep : Epilogue base l initial (found base (record l j.val).base s) := by
    refine ⟨read_put _ _ _,?_,Eq.trans ?_ h.fixed⟩
    · simp only [found,advanceData]
      repeat rw [read_put_other _ _ _ _ (by decide)]
      exact h.sp
    · unfold fixedRegs
      apply Prod.ext <;> simp only [found,advanceData] <;>
        (repeat rw [read_put_other _ _ _ _ (by decide)])
  obtain ⟨v,run,mem,abi,res⟩ := leave o ep ⟨o.space.upper_valid,h.frame.saved⟩ access
  have unchanged : (ramView p v) = (ramView p s) := by
    change v.mem = s.mem at mem
    unfold ramView view; rw [mem]
  refine ⟨v,path.append run,unchanged,abi,res.trans ?_⟩
  simp only [found,advanceData]
  repeat rw [read_put_other _ _ _ _ (by decide)]
  rw [read_put]


end Discv5.RequestStart.RISCV64
