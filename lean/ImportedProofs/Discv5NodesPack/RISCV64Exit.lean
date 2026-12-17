import ImportedProofs.Discv5NodesPack.RISCV64Recovery

noncomputable section

namespace Discv5.NodesPack.RISCV64
open SendMessage (Layout Input Word)
open NodesSend (Request Record)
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

variable {flag : Word} {l : Layout} {i : Input} {r : Request} {code : Address → Prop}
variable {p : Placement} {initial s t : Machine} {base : Address}

open PacketEncode.RISCV64 (fixedRegs)

structure Returned (initial t : Machine) : Prop where
  pc : t.regs.get? .PC = some (link initial)
  sp : t.regs.get? .x2 = initial.regs.get? .x2
  saved : ∀ j < 13, savedGpr t j = savedGpr initial j
  fixed : fixedRegs t = fixedRegs initial

structure Epilogue (base : Address) (l : Layout) (initial t : Machine) : Prop where
  pc : t.regs.get? .PC = some (sitePC base 47)
  sp : t.regs.get? .x2 = some (level l)
  fixed : fixedRegs t = fixedRegs initial

theorem leave (o : Start p base l i r flag code initial) (e : Epilogue base l initial t)
    (saved : SameBytes (ramView p (pushState p initial base 13)) (ramView p t) (outer l))
    (platform : ExitPlatform p initial t base) :
    ∃ v, BodyReplay base (link initial) t (exitTrace initial base) v ∧ v.mem = t.mem ∧
      Returned initial v ∧ v.regs.get? .x10 = t.regs.get? .x10 := by
  have distinct : DistinctSlots p initial :=
    fun q z h k => o.distinct q z (.inl (.inl (.inr (o.covers h)))) (.inl (.inl (.inr (o.covers k))))
  have restore := restore_frame o.entry o.parent distinct saved platform
  have top := (e.sp).trans (congrArg some o.sp.symm)
  have pc := e.pc
  obtain ⟨v,path,frame,mem,pc',res,sp',regs⟩ := finish o.entry restore pc top
  have platform' : fixedRegs v = fixedRegs t :=
    Prod.ext (frame.stable.1.registers .x3 rfl) (frame.stable.1.registers .x4 rfl)
  exact ⟨v,path,mem,⟨pc',sp',regs,platform'.trans e.fixed⟩,res⟩

end Discv5.NodesPack.RISCV64
