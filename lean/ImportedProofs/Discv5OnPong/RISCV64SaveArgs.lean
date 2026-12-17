import ImportedProofs.Discv5OnPong.RISCV64FrameA
import ImportedProofs.Discv5OnPong.RISCV64FrameC
import ImportedProofs.Discv5OnPong.RISCV64FrameB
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

variable {c : Driver p base l i d code initial}

theorem Guard.follow (g : Guard p base initial s) (kept : Kept s t)
    (same : t.mem = s.mem) : Guard p base initial t :=
  fun u k mem => g u (kept.trans k) (mem.trans same)

theorem saveSeq_rule (_o : Start p base l i d code initial)
    (w : Inv p base l i d code initial .saveSeq s) (guard : Guard p base initial s) :
    Total (Step c) (Audit c) (.body .saveSeq) s (Inv p base l i d code initial .loadId) := by
  obtain ⟨h,clean,full,decoded,value⟩ := w
  obtain ⟨path,_⟩ := takeSeq_run guard h.pc value
  have step := travel_takeSeq base (sequenceOf i) s
  have pins := step.pins h (advance_pc _ _ _ _)
  apply local_step path (by intro e; cases e)
  exact ⟨pins,by rw [step.data p]; exact clean,
    full,decoded,
    by unfold takeSeqState; exact advance_here _ _ _ _ (by decide)⟩

theorem saveRequest_rule (_o : Start p base l i d code initial)
    (w : Inv p base l i d code initial .saveRequest s) (guard : Guard p base initial s) :
    Total (Step c) (Audit c) (.body .saveRequest) s (Inv p base l i d code initial .ipField) := by
  obtain ⟨h,clean,selected,seq,value⟩ := w
  obtain ⟨path,_⟩ := takeRequest_run guard h.pc value
  have step := travel_takeRequest base (record l (indexOf i)).base s
  have pins := step.pins h (advance_pc _ _ _ _)
  apply local_step path (by intro e; cases e)
  exact ⟨pins,by rw [step.data p]; exact clean,
    selected,by rw [takeRequestState,advance_other _ _ _ _ _ (by decide) (by decide) (by decide)]; exact seq,
    by unfold takeRequestState; exact advance_here _ _ _ _ (by decide)⟩

end Discv5.OnPong.RISCV64
