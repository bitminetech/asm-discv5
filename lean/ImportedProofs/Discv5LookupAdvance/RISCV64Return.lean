import ImportedProofs.Discv5LookupAdvance.RISCV64Recover
noncomputable section

namespace Discv5.LookupAdvance.RISCV64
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

variable {l : Layout} {i : Input} {peers : Peers} {d : SendMessage.Input} {code : Address → Prop}
variable {initial s t : Machine} {p : Placement} {base : Address}
variable {j : Fin 16} {cand : Candidate} {progress : Progress}

open PacketEncode (SameBytes)

structure Returned (initial t : Machine) : Prop where
  pc : t.regs.get? .PC = some (link initial)
  sp : t.regs.get? .x2 = initial.regs.get? .x2
  saved : ∀ j < 13, savedGpr t j = savedGpr initial j
  fixed : fixedRegs t = fixedRegs initial

theorem leave (o : Start p base l i peers d code initial) (e : Pinned p base l i code initial (sitePC base 76) t)
    (platform : ExitPlatform p initial t base) :
    ∃ v, BodyReplay base (link initial) t (exitTrace initial base) v ∧ v.mem = t.mem ∧
      Returned initial v ∧ v.regs.get? .x10 = t.regs.get? .x10 := by
  have saved : SameBytes (ramView p (pushState p initial base 13)) (ramView p t) (outer l) :=
    ⟨o.envelope.outer_valid,fun q hit => e.frame q (.inr hit)⟩
  have distinct : DistinctSlots p initial :=
    fun q z h k => o.linear.unique q z (.inl (.inr (o.covers h))) (.inl (.inr (o.covers k)))
  have restore := restore_frame o.entry o.parent distinct saved platform
  have top := (e.sp).trans (congrArg some o.sp.symm)
  have pc := e.pc
  obtain ⟨v,path,frame,mem,pc',res,sp',regs⟩ := finish o.entry restore pc top
  have platform' : fixedRegs v = fixedRegs t :=
    Prod.ext (frame.stable.1.registers .x3 rfl) (frame.stable.1.registers .x4 rfl)
  exact ⟨v,path,mem,⟨pc',sp',regs,platform'.trans e.fixed⟩,res⟩

end Discv5.LookupAdvance.RISCV64
