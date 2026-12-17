import ImportedProofs.Discv5OnNodes.RISCV64Retire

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

open OnAddNode.RISCV64 (reader)
open EthLib.Serialization.Rlp (Item)
variable {image : ENRDecode.RISCV64.LinkedImage} {x : Item}

variable {c : Driver p base l i d code initial}

theorem deadline_aligned (o : Start p base l i d code initial) (sel : Selected i) :
    (requestPtr l i + 128#64).toNat % 8 = 0 := by
  have small := sel.index
  have len : l.stateArea.bytes = 245392 := rfl
  have eq : (requestPtr l i + 128#64).toNat = l.state.toNat + (233136 + 152 * indexOf i + 128) := by
    change (l.state + BitVec.ofNat 64 (233136 + 152 * indexOf i) + 128#64).toNat = _
    rw [BitVec.add_assoc,show 128#64 = BitVec.ofNat 64 128 from rfl,← BitVec.ofNat_add]
    exact SendMessage.offset_nat (n := 8) o.retire.valid.state.1 (by omega) (by decide)
  rw [eq]
  have := o.linear.aligned
  omega

theorem extend_rule (o : Start p base l i d code initial)
    (w : Inv p base l i d code initial .extend s) (guard : Guard p base initial s)
    (read : ∀ t, Kept s t → t.mem = s.mem → WordRead p t (l.scratch.base+24#64))
    (write : ∀ t, Kept s t → t.mem = s.mem → Bucket.RISCV64.OrdinaryWordWrite
      (put t .nextPC (fallPC base 113)) (requestPtr l i + 128#64) (p.physical (requestPtr l i + 128#64))) :
    Total (Step c) (Audit c) (.body .extend) s (Inv p base l i d code initial .leave) := by
  obtain ⟨h,data,req,more⟩ := w
  have pending := data.1.choose_spec.1
  have now : (ramView p s).read64 (l.scratch.base+24#64) = i.now :=
    pending.core.now.trans pending.clock
  have area : SendMessage.Within (Crypto.Baseline.Region.mk (requestPtr l i + 128#64) 8) l.stateArea :=
    request_cell o.before.valid pending.selected (off := 128) (width := 8) (by decide) (by decide)
  have align := deadline_aligned o pending.selected
  rw [view_word] at now
  obtain ⟨pathA,keptA⟩ := readNow_run guard h.pc h.work read now
  have prev := travel_readNow base i.now s
  have curA := prev.pins h (advance_pc _ _ _ _)
  have value : (readNowState base i.now s).regs.get? .x5 = some i.now := by
    unfold readNowState; exact advance_here _ _ _ _ (by decide)
  obtain ⟨pathB,keptB⟩ := addSecond_run (guard.follow keptA prev.mem) curA.pc value
  have step := prev.trans (travel_addSecond base i.now (readNowState base i.now s))
  have pin := step.pins h (advance_pc _ _ _ _)
  have keep := keptA.trans keptB
  have addr : (addSecondState base i.now (readNowState base i.now s)).regs.get? .x9 = some (requestPtr l i) := by
    simp (disch := decide) only [addSecondState,readNowState,advanceData,read_put_other]
    exact req
  have word : (addSecondState base i.now (readNowState base i.now s)).regs.get? .x5 = some (i.now+1000) := by
    unfold addSecondState; exact advance_here _ _ _ _ (by decide)
  have pathC := extendDeadline_run (guard.follow keep step.mem) pin.pc addr word
    (write _ keep step.mem) align
  obtain ⟨patch,pins⟩ := edit8 o (i.now+1000) 113 area align pin
  rw [show fallPC base 113 = sitePC base 114 from pc_add base 113 114 _ rfl] at pins
  apply local_step (pathA.append (pathB.append pathC)) (by intro e; cases e)
  exact ⟨pins,data.extend (record_views p _) more patch⟩

end Discv5.OnNodes.RISCV64
