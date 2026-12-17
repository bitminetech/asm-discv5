import ImportedProofs.Discv5OnNodes.RISCV64First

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

theorem field_present (o : Start p base l i d code initial)
    (ok : i.query.children[2]? ≠ none) : field l i.query 2 ≠ 0#64 := by
  cases e : i.query.children[2]? with
  | none => contradiction
  | some x => exact o.before.decoded.field_nonzero o.before.valid (r := 2) e

theorem present_rule (o : Start p base l i d code initial)
    (ok : i.query.children[2]? ≠ none)
    (w : Inv p base l i d code initial .present s) (guard : Guard p base initial s) :
    Total (Step c) (Audit c) (.body .present) s (Inv p base l i d code initial .kind) := by
  obtain ⟨h,clean,full,decoded,seq,test⟩ := w
  have nz := field_present o ok
  obtain ⟨path,_⟩ := msg_field_2Result_run guard h.pc test
  have step := travel_msg_field_2Result base (field l i.query 2) s
  have pins := step.pins h (branch_pc _ _)
  have pick : msg_field_2ResultTarget (field l i.query 2) = 29 := by unfold msg_field_2ResultTarget; exact if_neg (fun h => nz (eq_of_beq h))
  rw [pick] at pins
  apply local_step path (by intro e; cases e)
  exact ⟨pins,by rw [(step.data p)]; exact clean,
    full,decoded,
    by rw [msg_field_2ResultState,branch_other _ _ _ (by decide) (by decide)]; exact seq,
    ok,
    by rw [msg_field_2ResultState,branch_other _ _ _ (by decide) (by decide)]; exact test⟩

theorem missing_rule (_o : Start p base l i d code initial)
    (bad : ¬ (i.query.children[2]? ≠ none))
    (w : Inv p base l i d code initial .present s) (guard : Guard p base initial s) :
    Total (Step c) (Audit c) (.body .present) s (Inv p base l i d code initial .leave) := by
  obtain ⟨h,clean,full,decoded,seq,test⟩ := w
  have miss := not_not.mp bad
  have zero : field l i.query 2 = 0#64 := OnPong.field_missing l (r := 2) miss
  have absent : entries i.query = none := by simp [entries,miss]
  obtain ⟨path,_⟩ := msg_field_2Result_run guard h.pc test
  have step := travel_msg_field_2Result base (field l i.query 2) s
  have pins := step.pins h (branch_pc _ _)
  have pick : msg_field_2ResultTarget (field l i.query 2) = 114 := by rw [zero]; rfl
  rw [pick] at pins
  apply local_step path (by intro e; cases e)
  exact ⟨pins,.rejected (not_selected (.inr (.inr (.inl absent)))) (by rw [step.data p]; exact clean)⟩

theorem kind_rule (o : Start p base l i d code initial)
    (ok : entries i.query ≠ none)
    (w : Inv p base l i d code initial .kind s) (guard : Guard p base initial s)
    (read : ∀ t, Kept s t → t.mem = s.mem → WordRead p t ((field l i.query 2)+0#64)) :
    Total (Step c) (Audit c) (.body .kind) s (Inv p base l i d code initial .saveRoot) := by
  obtain ⟨h,clean,full,decoded,seq,present,value⟩ := w
  have live := field_present o present
  have data := o.before.keep clean
  have dataEq : (ramView p s).read64 (field l i.query 2) = ((ramView p s).read64 (field l i.query 2)) := rfl
  have raw : mappedBytes (view p s) ((field l i.query 2)+0#64) 8 = ((ramView p s).read64 (field l i.query 2)) := by
    rw [BitVec.add_zero,← view_word]
  obtain ⟨pathA,keptA⟩ := readKind_run guard h.pc value read raw
  have stepA := travel_readKind base (field l i.query 2) ((ramView p s).read64 (field l i.query 2)) s
  have pinsA := stepA.pins h (advance_pc _ _ _ _)
  have guardA := Guard.follow guard keptA stepA.mem
  have readVal : (readKindState base (field l i.query 2) ((ramView p s).read64 (field l i.query 2)) s).regs.get? .x5 = some ((ramView p s).read64 (field l i.query 2)) := by unfold readKindState; exact advance_here _ _ _ _ (by decide)
  obtain ⟨path,_⟩ := kind_run guardA pinsA.pc readVal
  have step := stepA.trans (travel_kind base ((ramView p s).read64 (field l i.query 2)) (readKindState base (field l i.query 2) ((ramView p s).read64 (field l i.query 2)) s))
  have pins := step.pins h (branch_pc _ _)
  have branch : ((ramView p s).read64 (field l i.query 2)) = 2#64 := by
    exact (kind_eq data.decoded live).mpr ok
  have pick : kindTarget ((ramView p s).read64 (field l i.query 2)) = 33 := by simp [kindTarget,kindJump]; exact branch
  rw [pick] at pins
  apply local_step (pathA.append path) (by intro e; cases e)
  exact ⟨pins,by rw [step.data p]; exact clean,
    full,decoded,ok,
    by simp (disch := decide) only [kindState,branchState,readKindState,advanceData,read_put_other]; exact seq,
    by simp (disch := decide) only [kindState,branchState,readKindState,advanceData,read_put_other,read_put]⟩

theorem notList_rule (o : Start p base l i d code initial)
    (bad : ¬ (entries i.query ≠ none))
    (w : Inv p base l i d code initial .kind s) (guard : Guard p base initial s)
    (read : ∀ t, Kept s t → t.mem = s.mem → WordRead p t ((field l i.query 2)+0#64)) :
    Total (Step c) (Audit c) (.body .kind) s (Inv p base l i d code initial .leave) := by
  obtain ⟨h,clean,full,decoded,seq,present,value⟩ := w
  have live := field_present o present
  have data := o.before.keep clean
  have dataEq : (ramView p s).read64 (field l i.query 2) = ((ramView p s).read64 (field l i.query 2)) := rfl
  have raw : mappedBytes (view p s) ((field l i.query 2)+0#64) 8 = ((ramView p s).read64 (field l i.query 2)) := by
    rw [BitVec.add_zero,← view_word]
  obtain ⟨pathA,keptA⟩ := readKind_run guard h.pc value read raw
  have stepA := travel_readKind base (field l i.query 2) ((ramView p s).read64 (field l i.query 2)) s
  have pinsA := stepA.pins h (advance_pc _ _ _ _)
  have guardA := Guard.follow guard keptA stepA.mem
  have readVal : (readKindState base (field l i.query 2) ((ramView p s).read64 (field l i.query 2)) s).regs.get? .x5 = some ((ramView p s).read64 (field l i.query 2)) := by unfold readKindState; exact advance_here _ _ _ _ (by decide)
  obtain ⟨path,_⟩ := kind_run guardA pinsA.pc readVal
  have step := stepA.trans (travel_kind base ((ramView p s).read64 (field l i.query 2)) (readKindState base (field l i.query 2) ((ramView p s).read64 (field l i.query 2)) s))
  have pins := step.pins h (branch_pc _ _)
  have branch : ((ramView p s).read64 (field l i.query 2)) ≠ 2#64 := by
    exact fun e => bad ((kind_eq data.decoded live).mp e)
  have pick : kindTarget ((ramView p s).read64 (field l i.query 2)) = 114 := by simp [kindTarget,kindJump]; exact branch
  rw [pick] at pins
  apply local_step (pathA.append path) (by intro e; cases e)
  exact ⟨pins,.rejected (not_selected (.inr (.inr (.inl (not_not.mp bad))))) (by rw [step.data p]; exact clean)⟩

theorem saveRoot_rule (w : Inv p base l i d code initial .saveRoot s) :
    Total (Step c) (Audit c) (.body .saveRoot) s (Inv p base l i d code initial .loadId) :=
  local_step (.done s) (by intro e; cases e) w

end Discv5.OnNodes.RISCV64
