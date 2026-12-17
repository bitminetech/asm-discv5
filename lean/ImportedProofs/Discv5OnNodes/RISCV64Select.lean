import ImportedProofs.Discv5OnNodes.RISCV64Cap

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

theorem select_rule (o : Start p base l i d code initial)
    (w : Inv p base l i d code initial .select s) (guard : Guard p base initial s)
    (read : ∀ t, Kept s t → t.mem = s.mem → ByteRead p t (requestPtr l i + 126#64)) :
    Total (Step c) (Audit c) (.body .select) s
      (Inv p base l i d code initial (if (chosen i).purpose = 1 then .activate else .prepare)) := by
  obtain ⟨h,clean,sel,count,root,value⟩ := w
  have details := (o.before.keep clean).routing.details _ sel.index
  let a := selectRequestState base (record l (indexOf i)).base s
  let b := purposeState base ((chosen i).purpose.zeroExtend 64) a
  obtain ⟨pa,ka⟩ := selectRequest_run guard h.pc value
  have first := travel_selectRequest base (record l (indexOf i)).base s
  have ha := first.pins h (advance_pc _ _ _ _)
  have ptr : a.regs.get? .x9 = some (requestPtr l i) := by
    simp (disch := decide) only [a,selectRequestState,advanceData,read_put_other,read_put]
    rfl
  have raw : mappedBytes (view p s) (requestPtr l i + 126#64) 1 = (chosen i).purpose :=
    details.purpose
  obtain ⟨pb,kb⟩ := purpose_run (guard.follow ka first.mem) ha.pc ptr
    (fun t k m => read t (ka.trans k) (m.trans first.mem)) (congrArg (BitVec.zeroExtend 64) raw)
  have prev := first.trans (travel_purpose base ((chosen i).purpose.zeroExtend 64) a)
  have hb := prev.pins h (advance_pc _ _ _ _)
  have arg : b.regs.get? .x5 = some ((chosen i).purpose.zeroExtend 64) := by
    unfold b purposeState; exact advance_here _ _ _ _ (by decide)
  obtain ⟨pc,_⟩ := forLookup_run (guard.follow (ka.trans kb) prev.mem) hb.pc arg
  have step := prev.trans (travel_forLookup base ((chosen i).purpose.zeroExtend 64) b)
  have pins := step.pins h (branch_pc _ _)
  have same : ((chosen i).purpose.zeroExtend 64) = 1#64 ↔ (chosen i).purpose = 1 := by
    constructor
    · intro eq
      have fit := (chosen i).purpose.isLt
      have v := congrArg BitVec.toNat eq
      rw [widen,num_nat (by omega)] at v
      exact BitVec.eq_of_toNat_eq v
    · intro eq; rw [eq]; rfl
  apply local_step ((pa.append pb).append pc) (by intro e; cases e)
  split
  · rename_i lookup
    have pick : forLookupTarget ((chosen i).purpose.zeroExtend 64) = 47 := by rw [lookup]; rfl
    rw [pick] at pins
    exact ⟨pins,clean,sel,by simp (disch := decide) only [forLookupState,purposeState,selectRequestState,branchState,advanceData,read_put_other]; exact count,
      by simp (disch := decide) only [forLookupState,purposeState,selectRequestState,branchState,advanceData,read_put_other]; exact root,
      by simp (disch := decide) only [forLookupState,purposeState,selectRequestState,branchState,advanceData,read_put_other,read_put],
      lookup,by simp (disch := decide) only [forLookupState,purposeState,selectRequestState,branchState,advanceData,read_put_other,read_put]; rfl⟩
  · rename_i other
    have pick : forLookupTarget ((chosen i).purpose.zeroExtend 64) = 58 := by
      simp [forLookupTarget,forLookupJump]
      exact fun eq => other (same.mp eq)
    have none : lookupAddr l i = 0#64 := by
      unfold lookupAddr selected selectLookup
      rw [if_neg (fun h => other h.1)]; rfl
    rw [pick] at pins
    refine ⟨pins,clean,sel,by simp (disch := decide) only [forLookupState,purposeState,selectRequestState,branchState,advanceData,read_put_other]; exact count,
      by simp (disch := decide) only [forLookupState,purposeState,selectRequestState,branchState,advanceData,read_put_other]; exact root,
      by simp (disch := decide) only [forLookupState,purposeState,selectRequestState,branchState,advanceData,read_put_other,read_put],?_⟩
    rw [none]
    simp (disch := decide) only [forLookupState,purposeState,selectRequestState,branchState,advanceData,read_put_other,read_put]
    rfl

end Discv5.OnNodes.RISCV64
