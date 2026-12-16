import ImportedProofs.Discv5OnTalkReq.Keep
import ImportedProofs.Discv5OnTalkReq.RISCV64Back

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

def second (p : Placement) (base : Address) (l : Layout) (id : Id) (t : Machine) :=
  let q := OnTalkReq.destination l id
  replyCall (appended p t base q) base l.scratch.base q

theorem stored (g : Space l i id code) (distinct : Reply.RISCV64.Unique p l (loan l code)) :
    Appended l code id (ramView p t) (ramView p (appended p t base (OnTalkReq.destination l id))) := by
  let q := OnTalkReq.destination l id
  have effect := store_value (prepared t base) (sitePC base 18) (p.physical q) 128
  constructor
  · exact congrArg (fun z => Option.getD z 0) effect.2.1
  · intro addr loc ne
    have area := (g.data (.inr (.inl (g.inner.source.2 _ g.last)))).1
    have away : p.physical addr ≠ p.physical q := fun h => ne (distinct _ _ loc area h)
    exact congrArg (fun z => Option.getD z 0) (effect.2.2 _ away)

theorem Start.retains {xs} (o : Start p base l i id code initial) (entry : ReqidOut.RISCV64.Entry p (first p base initial l) (childPC base .identifier))
    (run : ReqidOut.RISCV64.Completed (childPC base .identifier) (first p base initial l) t xs) :
    KeptBytes l i id code (ramView p initial) (ramView p (pushState p initial base 13)) (ramView p (second p base l id t)) := by
  obtain ⟨_,bytes⟩ := finish_bytes o.args entry run
  have frame := finish_effect o.args o.space o.distinct entry run
  refine retained o.space o.input o.save called_frame frame
    (stored (base := base) o.space o.distinct) ?_ bytes
  exact fun _ _ _ => rfl

end Discv5.OnTalkReq.RISCV64
