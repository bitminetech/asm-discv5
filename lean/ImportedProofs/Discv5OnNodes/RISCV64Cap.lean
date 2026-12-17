import ImportedProofs.Discv5OnNodes.RISCV64Raise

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

theorem cap_run {r req : Address}
    (guard : Guard p base initial s)
    (h : Pinned p base l code initial (sitePC base 96) s)
    (data : Scanned l i d code (ramView p initial) (reader p s) (ramView p s))
    (request : s.regs.get? .x9 = some req)
    (val : s.regs.get? .x23 = some r) :
    ∃ t, BodyReplay base (link initial) s
        (fiveTrace base ++ atCapTrace base ++ (if r.toNat < 5 then chooseTotalTrace base else [])) t ∧
      Kept s t ∧ t.mem = s.mem ∧ Pinned p base l code initial (sitePC base 99) t ∧
      Scanned l i d code (ramView p initial) (reader p t) (ramView p t) ∧
      t.regs.get? .x9 = some req ∧ t.regs.get? .x5 = some (capped r) := by
  obtain ⟨pa,ka⟩ := five_run guard h.pc
  have a := travel_five base s
  have cur := a.pins h (advance_pc _ _ _ _)
  have count : (fiveState base s).regs.get? .x23 = some r := by
    rw [fiveState,advance_other _ _ _ _ _ (by decide) (by decide) (by decide)]
    exact val
  have five : (fiveState base s).regs.get? .x5 = some 5 := by
    unfold fiveState; exact advance_here _ _ _ _ (by decide)
  obtain ⟨pb,kb⟩ := atCap_run (guard.follow ka a.mem) cur.pc count five
  have step := a.trans (travel_atCap base r 5 (fiveState base s))
  have pin := step.pins h (branch_pc _ _)
  have path := pa.append pb
  have keep := ka.trans kb
  by_cases small : r.toNat < 5
  · rw [if_pos small]
    have pick : atCapNext r 5 = 98 := by
      unfold atCapNext
      exact if_neg (fun eq => (Nat.not_le.mpr small) (of_decide_eq_true eq))
    rw [pick] at pin
    have arg : (atCapState base r 5 (fiveState base s)).regs.get? .x23 = some r := by
      rw [atCapState,branch_other _ _ _ (by decide) (by decide)]
      exact count
    obtain ⟨pc,kc⟩ := chooseTotal_run (guard.follow keep step.mem) pin.pc arg
    have last := travel_chooseTotal base r (atCapState base r 5 (fiveState base s))
    refine ⟨_,path.append pc,keep.trans kc,rfl,last.pins pin (advance_pc _ _ _ _),data,?_,?_⟩
    · simp (disch := decide) only [chooseTotalState,atCapState,fiveState,branchState,advanceData,read_put_other]
      exact request
    · rw [capped,if_pos small]
      unfold chooseTotalState
      exact advance_here _ _ _ _ (by decide)
  · rw [if_neg small,List.append_nil]
    have pick : atCapNext r 5 = 99 := by
      unfold atCapNext
      exact if_pos (decide_eq_true (Nat.le_of_not_lt small))
    rw [pick] at pin
    refine ⟨_,path,keep,rfl,pin,data,?_,?_⟩
    · simp (disch := decide) only [atCapState,fiveState,branchState,advanceData,read_put_other]
      exact request
    · rw [capped,if_neg small,atCapState,branch_other _ _ _ (by decide) (by decide)]
      exact five

theorem floor_run {r req : Address}
    (guard : Guard p base initial s)
    (h : Pinned p base l code initial (sitePC base 99) s)
    (data : Scanned l i d code (ramView p initial) (reader p s) (ramView p s))
    (request : s.regs.get? .x9 = some req)
    (val : s.regs.get? .x5 = some r) :
    ∃ t, BodyReplay base (link initial) s
        (positiveTrace base ++ (if r = 0 then oneTrace base else [])) t ∧
      Kept s t ∧ t.mem = s.mem ∧ Pinned p base l code initial (sitePC base 101) t ∧
      Scanned l i d code (ramView p initial) (reader p t) (ramView p t) ∧
      t.regs.get? .x9 = some req ∧ t.regs.get? .x5 = some (floorOne r) := by
  obtain ⟨pa,ka⟩ := positive_run guard h.pc val
  have a := travel_positive base r s
  have pin := a.pins h (branch_pc _ _)
  by_cases zero : r = 0
  · subst r
    rw [if_pos rfl]
    have pick : positiveTarget 0 = 100 := rfl
    rw [pick] at pin
    obtain ⟨pb,kb⟩ := one_run (guard.follow ka a.mem) pin.pc
    have last := travel_one base (positiveState base 0 s)
    refine ⟨_,pa.append pb,ka.trans kb,rfl,last.pins pin (advance_pc _ _ _ _),data,?_,?_⟩
    · simp (disch := decide) only [oneState,positiveState,branchState,advanceData,read_put_other]
      exact request
    · unfold oneState
      exact advance_here _ _ _ _ (by decide)
  · rw [if_neg zero,List.append_nil]
    have pick : positiveTarget r = 101 := by simp [positiveTarget]; exact zero
    rw [pick] at pin
    refine ⟨_,pa,ka,rfl,pin,data,?_,?_⟩
    · rw [positiveState,branch_other _ _ _ (by decide) (by decide)]
      exact request
    · rw [floorOne,if_neg zero,positiveState,branch_other _ _ _ (by decide) (by decide)]
      exact val

theorem setLimit_rule (o : Start p base l i d code initial)
    (w : Inv p base l i d code initial .setLimit s) (guard : Guard p base initial s)
    (write : ∀ t, Kept s t → t.mem = s.mem → ENREndpoint.RISCV64.OrdinaryWrite
      (put t .nextPC (fallPC base 101)) (requestPtr l i + 138#64) (p.physical (requestPtr l i + 138#64)) 1) :
    Total (Step c) (Audit c) (.body .setLimit) s (Inv p base l i d code initial .increase) := by
  obtain ⟨h,scan,req,count,zero⟩ := w
  obtain ⟨a,pa,ka,ma,ha,da,ra,ca⟩ := cap_run guard h scan req count
  obtain ⟨b,pb,kb,mb,hb,db,rb,cb⟩ := floor_run (guard.follow ka ma) ha da ra ca
  have area : SendMessage.Within (Crypto.Baseline.Region.mk (requestPtr l i+138#64) 1) l.stateArea :=
    request_cell o.before.valid scan.choose_spec.1.selected (off := 138) (width := 1) (by decide) (by decide)
  rw [fresh_limit zero] at cb
  have pc := setTotal_run (guard.follow (ka.trans kb) (mb.trans ma)) hb.pc rb cb
    (write b (ka.trans kb) (mb.trans ma))
  obtain ⟨patch,pins⟩ := edit1 o (num (limit (chosen i) (reported i))) 101 area hb
  rw [show fallPC base 101 = sitePC base 102 from pc_add base 101 102 _ rfl] at pins
  have path := (pa.append pb).append pc
  rw [← List.append_assoc _ (positiveTrace base)] at path
  apply local_step path (by intro e; cases e)
  refine ⟨pins,db.set (record_views p _) zero patch,?_,?_⟩
  · unfold setTotalState stored8
    rw [read_put_other _ _ _ _ (by decide)]
    change (put b .nextPC (fallPC base 101)).regs.get? .x9 = _
    rw [read_put_other _ _ _ _ (by decide)]
    exact rb
  · unfold setTotalState stored8
    rw [read_put_other _ _ _ _ (by decide)]
    change (put b .nextPC (fallPC base 101)).regs.get? .x5 = _
    rw [read_put_other _ _ _ _ (by decide)]
    exact cb

end Discv5.OnNodes.RISCV64
