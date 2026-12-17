import ImportedProofs.Discv5OnNodes.X86_64Cap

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

theorem select_rule (o : Start l i d code initial)
    (w : Inv l i d code initial .select s) (guard : Guard initial s) :
    Total (Step c) (Audit auth c) (.body .select) s
      (Inv l i d code initial (if (chosen i).purpose = 1 then .activate else .prepare)) := by
  obtain ⟨h,clean,sel,count,root,value⟩ := w
  have details := (o.before.keep clean).routing.details _ sel.index
  let a := selectRequestState initial.rip s
  obtain ⟨pa,ca⟩ := selectRequest_run o.entry (h.cursor o guard)
  have first := travel_selectRequest initial.rip s
  have ptr : a.regs.rbx = requestPtr l i := value
  obtain ⟨pc,cc⟩ := forLookup_run (v := (chosen i).purpose) o.entry ca ptr details.purpose (o.valid _)
  have step := first.trans (travel_forLookup initial.rip (chosen i).purpose a)
  have pins := step.pins h cc.pc
  apply local_step (pa.append pc) (by intro e; cases e)
  split
  · rename_i lookup
    have pick : forLookupTarget (chosen i).purpose = 40 := by rw [lookup]; rfl
    rw [pick] at pins
    exact ⟨pins,clean,sel,count,
      root,
      value,
      lookup,rfl⟩
  · rename_i other
    have pick : forLookupTarget (chosen i).purpose = 46 := by
      simp [forLookupTarget,forLookupJump]
      exact other
    have none : lookupAddr l i = 0#64 := by
      unfold lookupAddr selected selectLookup
      rw [if_neg (fun h => other h.1)]; rfl
    rw [pick] at pins
    refine ⟨pins,clean,sel,count,
      root,
      value,?_⟩
    rw [none]
    rfl

end Discv5.OnNodes.X86_64
