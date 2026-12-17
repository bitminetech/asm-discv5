import ImportedProofs.Discv5OnNodes.Target
import ImportedProofs.Discv5OnNodes.ARM64Begin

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

open LookupAdvance (lookupArea)

theorem activate_rule (o : Start l i d code initial)
    (w : Inv l i d code initial .activate s) (guard : Guard initial s)
    (indexRead : s.mem.canRead (requestPtr l i + 127#64) 1 = true)
    (stateRead : s.mem.canRead (l.scratch.base + 8#64) 8 = true)
    (flagRead : s.mem.canRead ((lookupArea l (rowIndex i)).base + 32#64) 8 = true) :
    Total (Step c) (Audit c) (.body .activate) s (Inv l i d code initial .prepare) := by
  obtain ⟨h,clean,sel,count,root,req,tag,zero⟩ := w
  have data := o.before.keep clean
  have state := data.data.state
  have active := chosen_active sel data.routing tag
  have target := active_addr sel data.routing tag
  let a := whichState initial.pc (s.mem.read8 (requestPtr l i + 127)) s
  let b := scaled initial.pc (rowIndex i) a
  let t := table initial.pc l.state b
  have val : s.mem.read8 (requestPtr l i + 127#64) = (s.mem.read8 (requestPtr l i + 127)) := rfl
  obtain ⟨pa,ca⟩ := which_run o.entry (h.cursor o guard)
    (congrArg (· + 127#64) req) val indexRead
  have scale : a.readReg64 (.gpr 9) = num (rowIndex i).val := chosen_index sel data.routing tag
  obtain ⟨pb,cb⟩ := scale_run (j := rowIndex i) o.entry ca scale
  have first := (travel_which initial.pc (s.mem.read8 (requestPtr l i + 127)) s).trans (travel_scaled initial.pc (rowIndex i) a)
  have work := (first.pins h cb.pc).work
  obtain ⟨pt,ct⟩ := table_run o.entry cb work stateRead state
  have step := first.trans (travel_table initial.pc l.state b)
  have path := (pa.append pb).append pt
  have ptr : t.readReg64 (.gpr 10) = l.state + 238000 := rfl
  have offset : t.readReg64 (.gpr 9) = slotOffset (rowIndex i) := rfl
  obtain ⟨pu,cu⟩ := locate_run o.entry ct ptr offset
  let u := update t 23 (lookupArea l (rowIndex i)).base (sitePC initial.pc 50)
  have move : Travel t u := ⟨rfl,rfl,rfl,rfl,rfl,rfl⟩
  have pos : u.readReg64 (.gpr 23) = (lookupArea l (rowIndex i)).base := rfl
  obtain ⟨pv,cv⟩ := activeLookup_run o.entry cu (congrArg (· + 32#64) pos) active flagRead
  let v := activeLookupState initial.pc (activeFlag i) u
  have flag : v.readReg64 (.gpr 9) = activeFlag i := rfl
  obtain ⟨pw,cw⟩ := retain_run o.entry cv flag
  have step' := (step.trans move).trans (travel_activeLookup initial.pc (activeFlag i) u)
  have pins := (step'.trans (travel_retain initial.pc (activeFlag i) v)).pins h cw.pc
  apply local_step (((path.append pu).append pv).append pw) (by intro e; cases e)
  refine ⟨pins,clean,sel,count,root,req,?_⟩
  change retainChoice (activeFlag i) v = _
  have pos' : v.readReg64 (.gpr 23) = (lookupArea l (rowIndex i)).base := rfl
  rw [retainChoice,pos',target]
  by_cases flag : activeFlag i = 0#64 <;> simp [flag]

end Discv5.OnNodes.ARM64
