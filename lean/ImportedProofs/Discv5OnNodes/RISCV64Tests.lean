import ImportedProofs.Discv5OnNodes.RISCV64Ends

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

theorem Guard.follow (g : Guard p base initial s) (kept : Kept s t)
    (same : t.mem = s.mem) : Guard p base initial t :=
  fun u k mem => g u (kept.trans k) (mem.trans same)

theorem idSize_rule (o : Start p base l i d code initial)
    (ok : i.id.length = 8)
    (w : Inv p base l i d code initial .idSize s) (guard : Guard p base initial s)
    (read : ∀ t, Kept s t → t.mem = s.mem → WordRead p t (l.scratch.base+72#64)) :
    Total (Step c) (Audit c) (.body .idSize) s (Inv p base l i d code initial .totalField) := by
  obtain ⟨h,clean,arg⟩ := w
  have data := o.before.keep clean
  have dataEq : (ramView p s).read64 (l.scratch.base+72#64) = (BitVec.ofNat 64 i.id.length) := by
    rw [← data.size,BitVec.ofNat_toNat,BitVec.setWidth_eq]
    rfl
  have raw : mappedBytes (view p s) (l.scratch.base+72#64) 8 = (BitVec.ofNat 64 i.id.length) := by
    rw [← view_word]
    exact dataEq
  obtain ⟨pathA,keptA⟩ := readSize_run guard h.pc h.work read raw
  have stepA := travel_readSize base (BitVec.ofNat 64 i.id.length) s
  have pinsA := stepA.pins h (advance_pc _ _ _ _)
  have guardA := Guard.follow guard keptA stepA.mem
  have readVal : (readSizeState base (BitVec.ofNat 64 i.id.length) s).regs.get? .x5 = some (BitVec.ofNat 64 i.id.length) := by unfold readSizeState; exact advance_here _ _ _ _ (by decide)
  obtain ⟨path,_⟩ := idSize_run guardA pinsA.pc readVal
  have step := stepA.trans (travel_idSize base (BitVec.ofNat 64 i.id.length) (readSizeState base (BitVec.ofNat 64 i.id.length) s))
  have pins := step.pins h (branch_pc _ _)
  have branch : (BitVec.ofNat 64 i.id.length) = 8#64 := by
    rw [ok]
  have pick : idSizeTarget (BitVec.ofNat 64 i.id.length) = 18 := by simp [idSizeTarget,idSizeJump,branch]
  rw [pick] at pins
  apply local_step (pathA.append path) (by intro e; cases e)
  exact ⟨pins,by rw [step.data p]; exact clean,
    ok,
    by simp (disch := decide) only [idSizeState,branchState,readSizeState,advanceData,read_put_other]; exact arg⟩

theorem badId_rule (o : Start p base l i d code initial)
    (bad : ¬ (i.id.length = 8))
    (w : Inv p base l i d code initial .idSize s) (guard : Guard p base initial s)
    (read : ∀ t, Kept s t → t.mem = s.mem → WordRead p t (l.scratch.base+72#64)) :
    Total (Step c) (Audit c) (.body .idSize) s (Inv p base l i d code initial .leave) := by
  obtain ⟨h,clean,arg⟩ := w
  have data := o.before.keep clean
  have dataEq : (ramView p s).read64 (l.scratch.base+72#64) = (BitVec.ofNat 64 i.id.length) := by
    rw [← data.size,BitVec.ofNat_toNat,BitVec.setWidth_eq]
    rfl
  have raw : mappedBytes (view p s) (l.scratch.base+72#64) 8 = (BitVec.ofNat 64 i.id.length) := by
    rw [← view_word]
    exact dataEq
  obtain ⟨pathA,keptA⟩ := readSize_run guard h.pc h.work read raw
  have stepA := travel_readSize base (BitVec.ofNat 64 i.id.length) s
  have pinsA := stepA.pins h (advance_pc _ _ _ _)
  have guardA := Guard.follow guard keptA stepA.mem
  have readVal : (readSizeState base (BitVec.ofNat 64 i.id.length) s).regs.get? .x5 = some (BitVec.ofNat 64 i.id.length) := by unfold readSizeState; exact advance_here _ _ _ _ (by decide)
  obtain ⟨path,_⟩ := idSize_run guardA pinsA.pc readVal
  have step := stepA.trans (travel_idSize base (BitVec.ofNat 64 i.id.length) (readSizeState base (BitVec.ofNat 64 i.id.length) s))
  have pins := step.pins h (branch_pc _ _)
  have branch : (BitVec.ofNat 64 i.id.length) ≠ 8#64 := by
    intro h
    apply bad
    exact data.size.symm.trans (congrArg BitVec.toNat (dataEq.trans h))
  have pick : idSizeTarget (BitVec.ofNat 64 i.id.length) = 114 := by simp [idSizeTarget,idSizeJump,branch]
  rw [pick] at pins
  apply local_step (pathA.append path) (by intro e; cases e)
  exact ⟨pins,.rejected (not_selected (.inl bad)) (by rw [step.data p]; exact clean)⟩

theorem totalTest_rule (_o : Start p base l i d code initial)
    (ok : number i.query 1 ≠ none)
    (w : Inv p base l i d code initial .totalTest s) (guard : Guard p base initial s) :
    Total (Step c) (Audit c) (.body .totalTest) s (Inv p base l i d code initial .saveCount) := by
  obtain ⟨h,clean,full,status,word⟩ := w
  have live : number i.query 1 = some (reported i) := present_value 0 ok
  have value := word _ live
  rw [live] at status
  have test : s.regs.get? .x11 = some 1#64 := status
  obtain ⟨path,_⟩ := item_uintResult_run guard h.pc test
  have step := travel_item_uintResult base 1#64 s
  have pins := step.pins h (branch_pc _ _)
  have pick : item_uintResultTarget 1#64 = 24 := rfl
  rw [pick] at pins
  apply local_step path (by intro e; cases e)
  exact ⟨pins,by rw [(step.data p)]; exact clean,
    full,
    ok,
    by rw [item_uintResultState,branch_other _ _ _ (by decide) (by decide)]; exact value⟩

theorem invalidTotal_rule (_o : Start p base l i d code initial)
    (bad : ¬ (number i.query 1 ≠ none))
    (w : Inv p base l i d code initial .totalTest s) (guard : Guard p base initial s) :
    Total (Step c) (Audit c) (.body .totalTest) s (Inv p base l i d code initial .leave) := by
  obtain ⟨h,clean,full,status,word⟩ := w
  have miss := not_not.mp bad
  rw [miss] at status
  have test : s.regs.get? .x11 = some 0#64 := status
  obtain ⟨path,_⟩ := item_uintResult_run guard h.pc test
  have step := travel_item_uintResult base 0#64 s
  have pins := step.pins h (branch_pc _ _)
  have pick : item_uintResultTarget 0#64 = 114 := rfl
  rw [pick] at pins
  apply local_step path (by intro e; cases e)
  exact ⟨pins,.rejected (not_selected (.inr (.inl miss))) (by rw [(step.data p)]; exact clean)⟩

theorem matchTest_rule (o : Start p base l i d code initial)
    (ok : matched i ≠ none)
    (w : Inv p base l i d code initial .matchTest s) (guard : Guard p base initial s) :
    Total (Step c) (Audit c) (.body .matchTest) s (Inv p base l i d code initial .select) := by
  obtain ⟨h,clean,full,decoded,list,seq,root,value⟩ := w
  have selected := select_request full decoded list ok
  rw [record_address selected] at value
  have test := value
  have nz := record_nonzero o.before.valid selected.index
  obtain ⟨path,_⟩ := request_matchResult_run guard h.pc test
  have step := travel_request_matchResult base (record l (indexOf i)).base s
  have pins := step.pins h (branch_pc _ _)
  have pick : request_matchResultTarget (record l (indexOf i)).base = 42 := by unfold request_matchResultTarget; exact if_neg (fun h => nz (eq_of_beq h))
  rw [pick] at pins
  apply local_step path (by intro e; cases e)
  exact ⟨pins,by rw [(step.data p)]; exact clean,
    selected,
    by rw [request_matchResultState,branch_other _ _ _ (by decide) (by decide)]; exact seq,
    by rw [request_matchResultState,branch_other _ _ _ (by decide) (by decide)]; exact root,
    by rw [request_matchResultState,branch_other _ _ _ (by decide) (by decide)]; exact value⟩

theorem noRequest_rule (_o : Start p base l i d code initial)
    (bad : ¬ (matched i ≠ none))
    (w : Inv p base l i d code initial .matchTest s) (guard : Guard p base initial s) :
    Total (Step c) (Audit c) (.body .matchTest) s (Inv p base l i d code initial .leave) := by
  obtain ⟨h,clean,full,decoded,list,seq,root,value⟩ := w
  have miss := not_not.mp bad
  rw [requestAddress,miss] at value
  have test : s.regs.get? .x10 = some 0#64 := value
  obtain ⟨path,_⟩ := request_matchResult_run guard h.pc test
  have step := travel_request_matchResult base 0#64 s
  have pins := step.pins h (branch_pc _ _)
  have pick : request_matchResultTarget 0#64 = 114 := rfl
  rw [pick] at pins
  apply local_step path (by intro e; cases e)
  exact ⟨pins,.rejected (not_selected (.inr (.inr (.inr miss)))) (by rw [(step.data p)]; exact clean)⟩

theorem saveCount_rule (_o : Start p base l i d code initial)
    (w : Inv p base l i d code initial .saveCount s) (guard : Guard p base initial s) :
    Total (Step c) (Audit c) (.body .saveCount) s (Inv p base l i d code initial .recordsField) := by
  obtain ⟨h,clean,full,decoded,value⟩ := w
  obtain ⟨path,_⟩ := takeTotal_run guard h.pc value
  have step := travel_takeTotal base (reported i) s
  have pins := step.pins h (advance_pc _ _ _ _)
  apply local_step path (by intro e; cases e)
  exact ⟨pins,by rw [step.data p]; exact clean,
    full,decoded,
    by unfold takeTotalState; exact advance_here _ _ _ _ (by decide)⟩

end Discv5.OnNodes.RISCV64
