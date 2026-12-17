import ImportedProofs.Discv5OnNodes.Target
import ImportedProofs.Discv5OnNodes.X86_64Begin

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

open LookupAdvance (lookupArea)

theorem table_keeps (base ptr : Address) (j : Fin 4) (k : BitVec 8) (s : Cpu) :
    (table base ptr (scaled base j (whichState base k s))).regs.r14 = s.regs.r14 := by
  have ax (t : Cpu) (w pc : Word) : (movePC t .rax w pc).regs.r14 = t.regs.r14 := rfl
  have cx (t : Cpu) (w pc : Word) : (movePC t .rcx w pc).regs.r14 = t.regs.r14 := rfl
  have mul (t : Cpu) : (scaled base j t).regs.r14 = t.regs.r14 := rfl
  rw [table,ax,cx,mul,whichState,ax]

theorem retain_value (base flag addr : Address) (s : Cpu)
    (ptr : s.regs.rax = addr) (zero : s.regs.r14 = 0#64) :
    (retainState base flag s).regs.r14 = if flag = 0 then 0 else addr := by
  change (if !(flag == 0#64) then s.regs.rax else s.regs.r14) = _
  rw [ptr,zero]
  by_cases test : flag = 0#64 <;> simp [test]

theorem activate_rule (o : Start l i d code initial)
    (w : Inv l i d code initial .activate s) (guard : Guard initial s) :
    Total (Step c) (Audit auth c) (.body .activate) s (Inv l i d code initial .prepare) := by
  obtain ⟨h,clean,sel,count,root,req,tag,zero⟩ := w
  have data := o.before.keep clean
  have state := data.data.state
  have active := chosen_active sel data.routing tag
  have target := active_addr sel data.routing tag
  let a := whichState initial.rip ((byteView s.mem).read8 (requestPtr l i + 127)) s
  let b := scaled initial.rip (rowIndex i) a
  let t := table initial.rip l.state b
  have val : (byteView s.mem).read8 (requestPtr l i + 127#64) = ((byteView s.mem).read8 (requestPtr l i + 127)) := rfl
  obtain ⟨pa,ca⟩ := which_run o.entry (h.cursor o guard)
    (congrArg (· + 127#64) req) val
  have scale : a.regs.rax = num (rowIndex i).val := chosen_index sel data.routing tag
  obtain ⟨pb,cb⟩ := scale_run (j := rowIndex i) o.entry ca scale
  have first := (travel_which initial.rip ((byteView s.mem).read8 (requestPtr l i + 127)) s).trans (travel_scaled initial.rip (rowIndex i) a)
  have work := (first.pins h cb.pc).work
  rw [← byteView_read64] at state active
  obtain ⟨pt,ct⟩ := table_run o.entry cb work state
  have step := first.trans (travel_table initial.rip l.state b)
  have path := (pa.append pb).append pt
  have slot : b.regs.rax = slotOffset (rowIndex i) := rfl
  have pos : t.regs.rax = (lookupArea l (rowIndex i)).base := located initial.rip l.state slot
  have active' : s.mem.readSize .q ((lookupArea l (rowIndex i)).base+32) = activeFlag i := active
  have raw : t.mem.readSize .q ((lookupArea l (rowIndex i)).base+32) = activeFlag i := by
    rw [step.mem]; exact active'
  obtain ⟨pu,cu⟩ := retain_run o.entry ct pos raw
  have pins := (step.trans (travel_retain initial.rip (activeFlag i) t)).pins h cu.pc
  apply local_step (path.append pu) (by intro e; cases e)
  have held : t.regs.r14 = 0#64 := (table_keeps initial.rip l.state (rowIndex i) ((byteView s.mem).read8 (requestPtr l i + 127)) s).trans zero
  have result := (retain_value initial.rip (activeFlag i) (lookupArea l (rowIndex i)).base t pos held).trans target.symm
  have total := step.trans (travel_retain initial.rip (activeFlag i) t)
  have saved : (retainState initial.rip (activeFlag i) t).regs.rbx = s.regs.rbx := by
    have ax (v : Cpu) (w pc : Word) : (movePC v .rax w pc).regs.rbx = v.regs.rbx := rfl
    have cx (v : Cpu) (w pc : Word) : (movePC v .rcx w pc).regs.rbx = v.regs.rbx := rfl
    have mul (v : Cpu) : (scaled initial.rip (rowIndex i) v).regs.rbx = v.regs.rbx := rfl
    have ret (v : Cpu) : (retainState initial.rip (activeFlag i) v).regs.rbx = v.regs.rbx := rfl
    rw [ret,show t = table initial.rip l.state b from rfl,table,ax,cx]
    exact (mul a).trans (ax s _ _)
  refine ⟨pins,?_,sel,?_,?_,saved.trans req,result⟩
  · rw [total.data]; exact clean
  · rw [total.data]; exact count
  · rw [total.data]; exact root

end Discv5.OnNodes.X86_64
