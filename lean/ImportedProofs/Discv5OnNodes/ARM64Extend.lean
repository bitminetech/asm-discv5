import ImportedProofs.Discv5OnNodes.ARM64Retire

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

theorem extend_rule (o : Start l i d code initial)
    (w : Inv l i d code initial .extend s) (guard : Guard initial s)
    (read : s.mem.canRead (l.scratch.base+24#64) 8 = true)
    (write : s.mem.canWrite (requestPtr l i + 128#64) 8 = true) :
    Total (Step c) (Audit c) (.body .extend) s (Inv l i d code initial .leave) := by
  obtain ⟨h,data,req,more⟩ := w
  have pending := data.1.choose_spec.1
  have now : s.mem.read64 (l.scratch.base+24#64) = i.now :=
    pending.core.now.trans pending.clock
  have area : SendMessage.Within (Crypto.Baseline.Region.mk (requestPtr l i + 128#64) 8) l.stateArea :=
    request_cell o.before.valid pending.selected (off := 128) (width := 8) (by decide) (by decide)
  obtain ⟨pathA,curA⟩ := readNow_run o.entry (h.cursor o guard) (congrArg (· + 24#64) h.work) now read
  obtain ⟨pathB,curB⟩ := addSecond_run o.entry curA
  have step := (travel_readNow initial.pc i.now s).trans (travel_addSecond initial.pc (readNowState initial.pc i.now s))
  have pin := step.pins h curB.pc
  have addr : (addSecondState initial.pc (readNowState initial.pc i.now s)).readReg64 (.gpr 19) = requestPtr l i := req
  have word : (addSecondState initial.pc (readNowState initial.pc i.now s)).readReg64 (.gpr 9) = i.now+1000 := rfl
  obtain ⟨pathC,_⟩ := extendDeadline_run o.entry curB (congrArg (· + 128#64) addr) word
    write (free_store o area)
  obtain ⟨patch,pins⟩ := edit8 o (i.now+1000) (sitePC initial.pc 111) area pin
  apply local_step (pathA.append (pathB.append pathC)) (by intro e; cases e)
  exact ⟨pins,data.extend (record_views _) more patch⟩

end Discv5.OnNodes.ARM64
