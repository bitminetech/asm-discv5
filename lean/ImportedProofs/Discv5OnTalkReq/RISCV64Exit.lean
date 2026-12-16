import ImportedProofs.Discv5OnTalkReq.RISCV64Recovery

noncomputable section

namespace Discv5.OnTalkReq.RISCV64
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

variable {l : Layout} {i : Input} {id : Id} {code : Address → Prop}
variable {p : Placement} {initial s t : Machine} {base : Address}

open PacketEncode.RISCV64 (fixedRegs)

theorem leave (o : Start p base l i id code initial)
    (u : Parameters l id (childPC base .reply) (sitePC base 22) s)
    (ret : SendMessage.RISCV64.Returned l s t)
    (fixed : fixedRegs s = fixedRegs initial)
    (saved : SameBytes (ramView p (pushState p initial base 13)) (ramView p t) (outer l))
    (platform : ExitPlatform p initial t base) :
    ∃ v, BodyReplay base (link initial) t (exitTrace initial base) v ∧ v.mem = t.mem ∧
      SendMessage.RISCV64.Returned l initial v := by
  have distinct : DistinctSlots p initial :=
    fun q z h k => o.distinct q z (.inl (.inr (o.covers h))) (.inl (.inr (o.covers k)))
  have restore := restore_frame o.entry o.parent distinct saved platform
  have top := (ret.sp.trans u.sp).trans (congrArg some o.sp.symm)
  have pc := ret.pc.trans (congrArg some u.link)
  obtain ⟨v,path,frame,mem,pc',value,sp',regs⟩ := finish o.entry restore pc top
  have platform' : fixedRegs v = fixedRegs t :=
    Prod.ext (frame.stable.1.registers .x3 rfl) (frame.stable.1.registers .x4 rfl)
  exact ⟨v,path,mem,pc',sp',value.trans ret.value,regs,platform'.trans (ret.fixed.trans fixed)⟩

end Discv5.OnTalkReq.RISCV64
