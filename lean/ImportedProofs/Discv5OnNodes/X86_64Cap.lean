import ImportedProofs.Discv5OnNodes.X86_64Raise

noncomputable section
namespace Discv5.OnNodes.X86_64
open OnPong (Bounds top own borrow reserve outer Setup SaveFrame Below in_word offset_record
  Query shape Decoded hdr records header_in field number width readId counts scratch_size)
open RequestDispatch
open SendMessage (Layout Word)
open PacketEncode (SameBytes)
open LookupAdvance (Unchanged)
open X86
open Crypto.X86_64 (byteView byteView_read64)
open Discv5.Baseline
open PacketEncode.X86_64 (fixedRegs)

open Discv5.NodeAdd.X86_64 (continuation)

open Discv5.NodeAdd.X86_64 (Access)

set_option maxRecDepth 32000
set_option maxHeartbeats 3000000

variable {l : Layout} {i : Input} {d : SendMessage.Input} {code : Address → Prop}
variable {initial s t : Cpu}
variable {n j : Nat} {q : Address}

open Bucket.X86_64 (read_write_word)

open OnAddNode.X86_64 (reader)
open EthLib.Serialization.Rlp (Item)
variable {image : ENRDecode.X86_64.LinkLayout} {x : Item}

variable {c : Driver l i d code initial}

theorem setLimit_rule (o : Start l i d code initial)
    (w : Inv l i d code initial .setLimit s) (guard : Guard initial s) :
    Total (Step c) (Audit auth c) (.body .setLimit) s (Inv l i d code initial .increase) := by
  obtain ⟨h,scan,req,count,zero⟩ := w
  have area : SendMessage.Within (Crypto.Baseline.Region.mk (requestPtr l i+138#64) 1) l.stateArea :=
    request_cell o.before.valid scan.choose_spec.1.selected (off := 138) (width := 1) (by decide) (by decide)
  rw [← byteView_read64] at count
  obtain ⟨p0,cur⟩ := takeTotalBack_run o.entry (h.cursor o guard)
    ((BitVec.add_zero _).trans h.sp) count
  let z := takeTotalBackState initial.rip (reported i) s
  have step0 := travel_takeTotalBack initial.rip (reported i) s
  let a := fiveState initial.rip z
  let b := capState initial.rip (reported i) 5 a
  let u := oneState initial.rip b
  let t := floorOneState initial.rip (capped (reported i)) u
  obtain ⟨pa,ca⟩ := five_run o.entry cur
  have val : a.regs.rax = reported i := rfl
  have five : a.regs.rcx = 5 := rfl
  obtain ⟨pb,cb⟩ := cap_run o.entry ca val five
  obtain ⟨pu,cu⟩ := one_run o.entry cb
  have cap : u.regs.rax = capped (reported i) := by
    change (if decide ((5#64).toNat ≤ (reported i).toNat) then a.regs.rcx else a.regs.rax) = _
    rw [five,val,capped]
    simp only [decide_eq_true_eq]
    change (if 5 ≤ (reported i).toNat then (5 : Word) else reported i) = _
    split <;> split <;> first | rfl | omega
  obtain ⟨pt,ct⟩ := floorOne_run o.entry cu cap
  have one : u.regs.rcx = 1 := rfl
  have value : t.regs.rax = num (limit (chosen i) (reported i)) := by
    rw [← fresh_limit zero]
    change (if capped (reported i) == 0#64 then u.regs.rcx else u.regs.rax) = _
    rw [cap,one,floorOne]
    by_cases test : capped (reported i) = 0#64 <;> simp [test]
  have addr : t.regs.rbx = requestPtr l i := req
  obtain ⟨pw,_⟩ := setTotal_run o.entry ct (congrArg (· + 138#64) addr)
    value (free_store o area)
  have step : Travel s t := by
    have first := step0.trans (travel_five initial.rip z)
    exact ((first.trans (travel_cap initial.rip (reported i) 5 a)).trans
      (travel_one initial.rip b)).trans (travel_floorOne initial.rip (capped (reported i)) u)
  have pin := step.pins h ct.pc
  obtain ⟨patch,pins⟩ := edit1 o (num (limit (chosen i) (reported i)))
    (sitePC initial.rip 77) area pin
  apply local_step ((((p0.append pa).append pb).append pu).append pt |>.append pw) (by intro e; cases e)
  exact ⟨pins,scan.set (record_views _) zero patch,addr,value⟩

end Discv5.OnNodes.X86_64
