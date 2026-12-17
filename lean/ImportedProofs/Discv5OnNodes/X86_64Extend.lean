import ImportedProofs.Discv5OnNodes.X86_64Retire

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

theorem extend_rule (o : Start l i d code initial)
    (w : Inv l i d code initial .extend s) (guard : Guard initial s) :
    Total (Step c) (Audit auth c) (.body .extend) s (Inv l i d code initial .leave) := by
  obtain ⟨h,data,req,more⟩ := w
  have pending := data.1.choose_spec.1
  have now : (byteView s.mem).read64 (l.scratch.base+24#64) = i.now :=
    pending.core.now.trans pending.clock
  have area : SendMessage.Within (Crypto.Baseline.Region.mk (requestPtr l i + 128#64) 8) l.stateArea :=
    request_cell o.before.valid pending.selected (off := 128) (width := 8) (by decide) (by decide)
  rw [← byteView_read64] at now
  obtain ⟨pathA,curA⟩ := readNow_run o.entry (h.cursor o guard) (congrArg (· + 24#64) h.work) now
  obtain ⟨pathB,curB⟩ := addSecond_run o.entry curA
  have step := (travel_readNow initial.rip i.now s).trans (travel_addSecond initial.rip (readNowState initial.rip i.now s))
  have pin := step.pins h curB.pc
  have addr : (addSecondState initial.rip (readNowState initial.rip i.now s)).regs.rbx = requestPtr l i := req
  have word : (addSecondState initial.rip (readNowState initial.rip i.now s)).regs.rax = i.now+1000 := rfl
  obtain ⟨pathC,_⟩ := extendDeadline_run o.entry curB (congrArg (· + 128#64) addr) word
    (free_store o area)
  obtain ⟨patch,pins⟩ := edit8 o (i.now+1000) (sitePC initial.rip 90) area pin
  apply local_step (pathA.append (pathB.append pathC)) (by intro e; cases e)
  exact ⟨pins,data.extend (record_views _) more patch⟩

end Discv5.OnNodes.X86_64
