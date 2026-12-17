import ImportedProofs.Discv5LookupAdvance.X86_64Choosing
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

theorem hold_rule (o : Start l i peers d code initial)
    (w : Inv l i peers d code initial (.delayed j progress) s) (guard : Guard initial s) :
    Total (Step c) (Audit auth c) (.body .defer) s (Inv l i peers d code initial (.next j progress.defer)) := by
  obtain ⟨path,ct,same⟩ := hold o w.1 guard
  refine local_step path (equal_queue o.space.valid same) ⟨ct,?_⟩
  rw [same]
  exact w.2.defer

theorem forward_rule (o : Start l i peers d code initial)
    (w : Inv l i peers d code initial (.next j progress) s) (guard : Guard initial s) :
    Total (Step c) (Audit auth c) (.body .advance) s (Inv l i peers d code initial (.query (j.val+1) progress)) := by
  obtain ⟨path,ct,same⟩ := forward o w.1 guard
  refine local_step path (equal_queue o.space.valid same) ⟨ct,?_⟩
  rw [same]
  exact w.2

theorem pack_rule (o : Start l i peers d code initial)
    (w : Inv l i peers d code initial (.pack j progress cand) s) (guard : Guard initial s) :
    Total (Step c) (Audit auth c) (.body .prepare) s (Inv l i peers d code initial (.request j progress cand)) := by
  obtain ⟨path,ct,packed,same⟩ := load_parameters o w.1 w.2.1 guard
  refine local_step path (equal_queue o.space.valid same) ⟨ct,packed,w.2.2.1,w.2.2.2.1,?_⟩
  rw [same]
  exact w.2.2.2.2

theorem settle_rule (o : Start l i peers d code initial)
    (w : Inv l i peers d code initial (.result j progress cand) s) (guard : Guard initial s) :
    Total (Step c) (Audit auth c) (.body (.result j.val (!progress.free.isEmpty))) s (Inv l i peers d code initial (.next j (progress.issued i j.val cand))) := by
  obtain ⟨t,path,ct,data,keep⟩ := settle o w.1 w.2.1 w.2.2 guard
  apply local_step (t := t) _ keep ⟨ct,data⟩
  rw [localTrace,slot_val]
  exact path

end Discv5.LookupAdvance.X86_64
