import ImportedProofs.Discv5LookupAdvance.RISCV64Forward
noncomputable section

namespace Discv5.LookupAdvance.RISCV64
open RequestDispatch
open Reply (upper)
open NodesSend (level nested)
open CandidateInsert (Candidate)
open RequestDispatch.RISCV64
open SendMessage (Layout)
open LeanRV64D LeanRV64D.Functions
open Discv5.Bucket.RISCV64 (Placement view)
open Discv5.LogDistance.RISCV64 (Machine)
open Discv5.PacketEncode.RISCV64 (ramView view_word)
open Discv5.RISCV64.LinuxRAM
open Discv5.Bucket.RISCV64 (savedGpr advanceData)
open Discv5.LogDistance.RISCV64 (link)
open Discv5.Baseline
open PacketEncode.RISCV64 (fixedRegs)

open Sail.ConcurrencyInterfaceV1
open Discv5.RISCV64.LinkedFetch
open Discv5.NodeAdd.RISCV64 (Kept branchState)
open Discv5.Bucket.RISCV64 (stackPointer)

open Discv5.Bucket.RISCV64 (stack pushState savedGpr Access Frame)
open Discv5.LogDistance.RISCV64 (Site)

set_option maxRecDepth 32000
set_option maxHeartbeats 3000000

variable {l : Layout} {i : Input} {peers : Peers} {d : SendMessage.Input} {code : Address → Prop}
variable {initial s t : Machine} {p : Placement} {base : Address}
variable {j : Fin 16} {cand : Candidate} {progress : Progress}

variable {c : Driver p base l i peers d code initial}

open Discv5.Bucket.RISCV64 (OrdinaryWordWrite)

theorem running_rule (o : Start p base l i peers d code initial)
    (w : Inv p base l i peers d code initial (.query i.candidates.length progress) s) (guard : Guard p base initial s)
    (grant : WordRead p (put s .nextPC (fallPC base 41)) ((lookupArea l i.lookup).base+48))
    (onFlag : i.active ≠ 0) (fit : progress.Fits i.candidates.length)
    (waits : ¬progress.complete) (live : ¬(i.pending = 0 ∧ i.fresh = []))
    (order : progress.log = attempts i) :
    Total (Step c) (Audit c) (.body .finish) s (Inv p base l i peers d code initial .leave) := by
  obtain ⟨t,path,ct,data,keep⟩ := finish_scan o w.1 w.2 guard grant
  rw [still_running fit o.validInput.1 waits] at ct
  exact local_step path (equal_queue o.space.valid keep) ⟨ct,data.running onFlag waits live order⟩

theorem finished_rule (o : Start p base l i peers d code initial)
    (w : Inv p base l i peers d code initial (.query i.candidates.length progress) s) (guard : Guard p base initial s)
    (grant : WordRead p (put s .nextPC (fallPC base 41)) ((lookupArea l i.lookup).base+48))
    (onFlag : i.active ≠ 0) (empty : progress.complete)
    (retire : i.pending = 0 ∧ i.fresh = []) (quiet : progress.log = []) :
    Total (Step c) (Audit c) (.body .finish) s (Inv p base l i peers d code initial .clear) := by
  obtain ⟨t,path,ct,data,keep⟩ := finish_scan o w.1 w.2 guard grant
  rw [all_done empty] at ct
  exact local_step path (equal_queue o.space.valid keep) ⟨ct,data.closing onFlag retire quiet o.state o.cap o.used⟩

theorem clear_rule (o : Start p base l i peers d code initial)
    (w : Inv p base l i peers d code initial .clear s) (guard : Guard p base initial s)
    (grant : OrdinaryWordWrite (put s .nextPC (fallPC base 71))
      ((lookupArea l i.lookup).base+32) (p.physical ((lookupArea l i.lookup).base+32)))
    (aligned : ((lookupArea l i.lookup).base+32).toNat % 8 = 0)
    (map : Mapped p l (loan l code) ((lookupArea l i.lookup).base+32) 8) :
    Total (Step c) (Audit c) (.body .clear) s (Inv p base l i peers d code initial .emit) := by
  obtain ⟨path,ct,data,keep⟩ := clear_active o w.1 w.2 guard grant aligned map
  exact local_step path keep ⟨ct,data⟩

theorem leave_rule (o : Start p base l i peers d code initial)
    (w : Inv p base l i peers d code initial .leave s) (platform : ExitPlatform p initial s base) :
    Total (Step c) (Audit c) (.body .leave) s (Inv p base l i peers d code initial .done) := by
  obtain ⟨t,path,same,ret,_⟩ := leave o w.1 platform
  have mem : ramView p t = ramView p s := by unfold ramView view; rw [same]
  refine local_step path (equal_queue o.space.valid mem) ⟨ret,?_⟩
  rw [mem]
  exact ⟨w.2,w.1.text o⟩

end Discv5.LookupAdvance.RISCV64
