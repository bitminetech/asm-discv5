import ImportedProofs.Discv5LookupAdvance.ARM64Forward
namespace Discv5.LookupAdvance.ARM64
open RequestDispatch
open Reply (upper)
open NodesSend (level nested)
open CandidateInsert (Candidate)
open RequestDispatch.ARM64
open SendMessage (Layout)
open Arm64
open Discv5.Baseline
open PacketEncode.ARM64 (fixedRegs)

open Discv5.Bucket.ARM64 (continuation)

open Discv5.Bucket.ARM64 (pushed stack Access setupTrace savedBytes saved_length)

set_option maxRecDepth 32000
set_option maxHeartbeats 3000000

variable {l : Layout} {i : Input} {peers : Peers} {d : SendMessage.Input} {code : Address → Prop}
variable {initial s t : State}
variable {j : Fin 16} {cand : Candidate} {progress : Progress}

variable {c : Driver l i peers d code initial}

theorem running_rule (o : Start l i peers d code initial)
    (w : Inv l i peers d code initial (.query i.candidates.length progress) s) (guard : Guard initial s)
    (grant : s.mem.canRead ((lookupArea l i.lookup).base+48) 8 = true)
    (onFlag : i.active ≠ 0) (fit : progress.Fits i.candidates.length)
    (waits : ¬progress.complete) (live : ¬(i.pending = 0 ∧ i.fresh = []))
    (order : progress.log = attempts i) :
    Total (Step c) (Audit c) (.body .finish) s (Inv l i peers d code initial .leave) := by
  obtain ⟨t,path,ct,data,keep⟩ := finish_scan o w.1 w.2 guard grant
  rw [still_running fit o.validInput.1 waits] at ct
  exact local_step path (equal_queue o.space.valid keep) ⟨ct,data.running onFlag waits live order⟩

theorem finished_rule (o : Start l i peers d code initial)
    (w : Inv l i peers d code initial (.query i.candidates.length progress) s) (guard : Guard initial s)
    (grant : s.mem.canRead ((lookupArea l i.lookup).base+48) 8 = true)
    (onFlag : i.active ≠ 0) (empty : progress.complete)
    (retire : i.pending = 0 ∧ i.fresh = []) (quiet : progress.log = []) :
    Total (Step c) (Audit c) (.body .finish) s (Inv l i peers d code initial .clear) := by
  obtain ⟨t,path,ct,data,keep⟩ := finish_scan o w.1 w.2 guard grant
  rw [all_done empty] at ct
  exact local_step path (equal_queue o.space.valid keep) ⟨ct,data.closing onFlag retire quiet o.state o.cap o.used⟩

theorem clear_rule (o : Start l i peers d code initial)
    (w : Inv l i peers d code initial .clear s) (guard : Guard initial s)
    (grant : s.mem.canWrite ((lookupArea l i.lookup).base+32) 8 = true) :
    Total (Step c) (Audit c) (.body .clear) s (Inv l i peers d code initial .emit) := by
  obtain ⟨path,ct,data,keep⟩ := clear_active o w.1 w.2 guard grant
  exact local_step path keep ⟨ct,data⟩

theorem leave_rule (o : Start l i peers d code initial)
    (w : Inv l i peers d code initial .leave s) (guard : Guard initial s)
    (read : ∀ q, (stack initial).Contains q → s.mem.canRead q 1 = true) :
    Total (Step c) (Audit c) (.body .leave) s (Inv l i peers d code initial .done) := by
  obtain ⟨t,path,same,ret,_⟩ := leave o w.1 guard read
  refine local_step path (equal_queue o.space.valid same) ⟨ret,?_⟩
  rw [same]
  exact ⟨w.2,w.1.text o⟩

end Discv5.LookupAdvance.ARM64
