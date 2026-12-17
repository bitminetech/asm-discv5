import ImportedProofs.Discv5OnNodes.Tally
import ImportedProofs.Discv5OnNodes.X86_64Visit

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

theorem known_rule (o : Start l i d code initial)
    (test : (chosen i).total = 0)
    (w : Inv l i d code initial .known s) (guard : Guard initial s) :
    Total (Step c) (Audit auth c) (.body .known) s (Inv l i d code initial .setLimit) := by
  obtain ⟨h,scan,req,count⟩ := w
  obtain ⟨pathA,cur⟩ := oldTotal_run o.entry (h.cursor o guard)
    (congrArg (· + 138#64) req) scan.details.total
  have prev := travel_oldTotal initial.rip (chosen i).total s
  have value : (oldTotalState initial.rip (chosen i).total s).regs.rax =
      (chosen i).total.zeroExtend 64 := rfl
  obtain ⟨pathB,cursor⟩ := knownTotal_run o.entry cur value (o.valid _)
  have step := prev.trans (travel_testedTotal initial.rip (chosen i).total (oldTotalState initial.rip (chosen i).total s))
  have pins := step.pins h cursor.pc
  have pick : knownTotalNext (chosen i).total = 69 := by
    rw [test]; rfl
  rw [pick] at pins
  apply local_step (pathA.append pathB) (by intro e; cases e)
  exact ⟨pins,scan,req,
    count,test⟩

theorem hasTotal_rule (o : Start l i d code initial)
    (test : ¬ ((chosen i).total = 0))
    (w : Inv l i d code initial .known s) (guard : Guard initial s) :
    Total (Step c) (Audit auth c) (.body .known) s (Inv l i d code initial .increase) := by
  obtain ⟨h,scan,req,count⟩ := w
  obtain ⟨pathA,cur⟩ := oldTotal_run o.entry (h.cursor o guard)
    (congrArg (· + 138#64) req) scan.details.total
  have prev := travel_oldTotal initial.rip (chosen i).total s
  have value : (oldTotalState initial.rip (chosen i).total s).regs.rax =
      (chosen i).total.zeroExtend 64 := rfl
  obtain ⟨pathB,cursor⟩ := knownTotal_run o.entry cur value (o.valid _)
  have step := prev.trans (travel_testedTotal initial.rip (chosen i).total (oldTotalState initial.rip (chosen i).total s))
  have pins := step.pins h cursor.pc
  have pick : knownTotalNext (chosen i).total = 77 := by
    simp [knownTotalNext]; exact test
  rw [pick] at pins
  apply local_step (pathA.append pathB) (by intro e; cases e)
  exact ⟨pins,scan.known test,req,
    saved_limit test _⟩

end Discv5.OnNodes.X86_64
