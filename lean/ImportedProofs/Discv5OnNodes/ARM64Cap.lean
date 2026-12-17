import ImportedProofs.Discv5OnNodes.ARM64Raise

noncomputable section
namespace Discv5.OnNodes.ARM64
open OnPong (Bounds top own borrow reserve outer Setup SaveFrame Below in_word offset_record
  Query shape Decoded hdr records header_in field number width readId counts scratch_size)
open RequestDispatch
open SendMessage (Layout Word)
open PacketEncode (SameBytes)
open LookupAdvance (Unchanged)
open Arm64
open Discv5.Baseline
open PacketEncode.ARM64 (fixedRegs)

open Discv5.Bucket.ARM64 (continuation)

open Discv5.Bucket.ARM64 (pushed stack Access setupTrace savedBytes saved_length)

set_option maxRecDepth 32000
set_option maxHeartbeats 3000000

variable {l : Layout} {i : Input} {d : SendMessage.Input} {code : Address → Prop}
variable {initial s t : State}
variable {n j : Nat} {q : Address}

open OnAddNode.ARM64 (reader)
open EthLib.Serialization.Rlp (Item)
variable {image : NodesRecord.ARM64.Binding} {x : Item}

variable {c : Driver l i d code initial}

theorem setLimit_rule (o : Start l i d code initial)
    (w : Inv l i d code initial .setLimit s) (guard : Guard initial s)
    (write : s.mem.canWrite (requestPtr l i+138#64) 1 = true) :
    Total (Step c) (Audit c) (.body .setLimit) s (Inv l i d code initial .increase) := by
  obtain ⟨h,scan,req,count,zero⟩ := w
  have area : SendMessage.Within (Crypto.Baseline.Region.mk (requestPtr l i+138#64) 1) l.stateArea :=
    request_cell o.before.valid scan.choose_spec.1.selected (off := 138) (width := 1) (by decide) (by decide)
  have cur := h.cursor o guard
  let z := s
  let a := fiveState initial.pc z
  let b := capState initial.pc (reported i) 5 a
  let u := oneState initial.pc b
  let t := floorOneState initial.pc (capped (reported i)) u
  obtain ⟨pa,ca⟩ := five_run o.entry cur
  have val : a.readReg64 (.gpr 25) = reported i := count
  have five : a.readReg64 (.gpr 9) = 5 := rfl
  obtain ⟨pb,cb⟩ := cap_run o.entry ca val five
  obtain ⟨pu,cu⟩ := one_run o.entry cb
  have cap : u.readReg64 (.gpr 9) = capped (reported i) := by
    change capChoice (reported i) 5 a = _
    rw [capChoice,val,five]
    simp only [decide_eq_true_eq]
    rfl
  obtain ⟨pt,ct⟩ := floorOne_run o.entry cu cap
  have one : u.readReg64 (.gpr 10) = 1 := rfl
  have value : t.readReg64 (.gpr 9) = num (limit (chosen i) (reported i)) := by
    rw [← fresh_limit zero]
    change floorOneChoice (capped (reported i)) u = _
    rw [floorOneChoice,cap,one,floorOne]
    by_cases test : capped (reported i) = 0#64 <;> simp [test]
  have addr : t.readReg64 (.gpr 19) = requestPtr l i := req
  have free := free_store o area 0 (by decide)
  rw [num,BitVec.add_zero] at free
  obtain ⟨pw,_⟩ := setTotal_run o.entry ct (congrArg (· + 138#64) addr)
    (congrArg (fun v : Word => v.truncate 8) value) write free
  have step : Travel s t := by
    have first := travel_five initial.pc z
    exact ((first.trans (travel_cap initial.pc (reported i) 5 a)).trans
      (travel_one initial.pc b)).trans (travel_floorOne initial.pc (capped (reported i)) u)
  have pin := step.pins h ct.pc
  obtain ⟨patch,pins⟩ := edit1 o (num (limit (chosen i) (reported i)))
    (sitePC initial.pc 98) area pin
  apply local_step (((pa.append pb).append pu).append pt |>.append pw) (by intro e; cases e)
  exact ⟨pins,scan.set (record_views _) zero patch,addr,value⟩

end Discv5.OnNodes.ARM64
