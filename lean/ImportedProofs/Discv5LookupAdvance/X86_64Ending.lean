import ImportedProofs.Discv5LookupAdvance.X86_64Forward
namespace Discv5.LookupAdvance.X86_64
open RequestDispatch
open Reply (upper)
open NodesSend (level nested)
open CandidateInsert (Candidate)
open RequestDispatch.X86_64
open SendMessage (Layout)
open X86
open Crypto.X86_64 (byteView byteView_read64)
open Discv5.Baseline
open PacketEncode.X86_64 (fixedRegs)

open Discv5.NodeAdd.X86_64 (continuation)

open Discv5.NodeAdd.X86_64 (Access)

set_option maxRecDepth 32000
set_option maxHeartbeats 3000000

variable {l : Layout} {i : Input} {peers : Peers} {d : SendMessage.Input} {code : Address → Prop}
variable {initial s t : Cpu} {auth : MsgFinish.X86_64.Authority}
variable {j : Fin 16} {cand : Candidate} {progress : Progress}

variable {auth : MsgFinish.X86_64.Authority}
variable {c : Driver l i peers d code initial}

theorem running_rule (o : Start l i peers d code initial)
    (w : Inv l i peers d code initial (.query i.candidates.length progress) s) (guard : Guard initial s)
    (onFlag : i.active ≠ 0) (fit : progress.Fits i.candidates.length)
    (waits : ¬progress.complete) (live : ¬(i.pending = 0 ∧ i.fresh = []))
    (order : progress.log = attempts i) :
    Total (Step c) (Audit auth c) (.body .finish) s (Inv l i peers d code initial .leave) := by
  obtain ⟨t,path,ct,data,keep⟩ := finish_scan o w.1 w.2 guard
  rw [still_running fit o.validInput.1 waits] at ct
  exact local_step path (equal_queue o.space.valid keep) ⟨ct,data.running onFlag waits live order⟩

theorem finished_rule (o : Start l i peers d code initial)
    (w : Inv l i peers d code initial (.query i.candidates.length progress) s) (guard : Guard initial s)
    (onFlag : i.active ≠ 0) (empty : progress.complete)
    (retire : i.pending = 0 ∧ i.fresh = []) (quiet : progress.log = []) :
    Total (Step c) (Audit auth c) (.body .finish) s (Inv l i peers d code initial .clear) := by
  obtain ⟨t,path,ct,data,keep⟩ := finish_scan o w.1 w.2 guard
  rw [all_done empty] at ct
  exact local_step path (equal_queue o.space.valid keep) ⟨ct,data.closing onFlag retire quiet o.state o.cap o.used⟩

theorem clear_rule (o : Start l i peers d code initial)
    (w : Inv l i peers d code initial .clear s) (guard : Guard initial s) :
    Total (Step c) (Audit auth c) (.body .clear) s (Inv l i peers d code initial .emit) := by
  obtain ⟨path,ct,data,keep⟩ := clear_active o w.1 w.2 guard
  exact local_step path keep ⟨ct,data⟩

theorem leave_rule (o : Start l i peers d code initial)
    (w : Inv l i peers d code initial .leave s) (guard : Guard initial s) :
    Total (Step c) (Audit auth c) (.body .leave) s (Inv l i peers d code initial .done) := by
  obtain ⟨t,path,same,ret,_⟩ := leave o w.1 guard
  refine local_step path (equal_queue o.space.valid (by rw [same])) ⟨ret,?_⟩
  rw [same]
  exact ⟨w.2,w.1.text o⟩

end Discv5.LookupAdvance.X86_64
