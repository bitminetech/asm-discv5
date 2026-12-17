import ImportedProofs.Discv5RequestEnd.ARM64Found
namespace Discv5.RequestEnd.ARM64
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

variable {l : Layout} {i : Input} {book : LookupAdvance.Peers} {d : SendMessage.Input} {code : Address → Prop}
variable {initial s t : State}
variable {k : Fin 4} {n : Nat} {q : Address}
open LookupStart (borrow reserve own top Bounds SaveFrame)
open LookupAdvance (StateAt Identified lookupArea lookup_inside LookupEdit)

variable {c : Driver l i book d code initial}

theorem success_rule (o : Start l i book d code initial) (ok : i.success ≠ 0)
    (w : Inv l i book d code initial (.capture n) s)
    (guard : Guard initial s)
    (grant : s.mem.canWrite ((peerBase i n)+108) 1 = true)
    (test : Guard initial (finishCheckState initial.pc (peerBase i n) (captured initial.pc (peerBase i n) s))) :
    Total (Step c) (Audit c) (.body (.capture n)) s (Inv l i book d code initial (.good n)) := by
  obtain ⟨h,arg,purpose,hit,⟨r,data⟩,prior⟩ := w
  obtain ⟨path,pins,routing,byte,written⟩ :=
    capture_check o h arg data purpose hit guard grant test
  have pick : statusTarget i.success = 21 := by
    change i.success ≠ 0#64 at ok
    simp [statusTarget,ok]
  rw [pick] at pins
  exact local_step path (by intro h; cases h)
    ⟨pins,ok,purpose,hit,data.layout.nodes,prior.append written⟩

theorem failure_rule (o : Start l i book d code initial) (err : i.success = 0)
    (w : Inv l i book d code initial (.capture n) s)
    (guard : Guard initial s)
    (grant : s.mem.canWrite ((peerBase i n)+108) 1 = true)
    (test : Guard initial (finishCheckState initial.pc (peerBase i n) (captured initial.pc (peerBase i n) s))) :
    Total (Step c) (Audit c) (.body (.capture n)) s (Inv l i book d code initial (.bad n)) := by
  obtain ⟨h,arg,purpose,hit,⟨r,data⟩,prior⟩ := w
  obtain ⟨path,pins,routing,byte,written⟩ :=
    capture_check o h arg data purpose hit guard grant test
  have pick : statusTarget i.success = 25 := by
    rw [err]; rfl
  rw [pick] at pins
  exact local_step path (by intro h; cases h)
    ⟨pins,err,purpose,hit,data.layout.nodes,routing,byte,prior.append written⟩

theorem good_rule (o : Start l i book d code initial)
    (w : Inv l i book d code initial (.good n) s)
    (guard : Guard initial s)
    (grant : (update s 9 1 (sitePC initial.pc 22)).mem.canWrite ((peerBase i n)+106) 1 = true)
    (clear : Guard initial (setLiveState initial.pc (peerBase i n) (update s 9 1 (sitePC initial.pc 22))))
    (writable : (setLiveState initial.pc (peerBase i n) (update s 9 1 (sitePC initial.pc 22))).mem.canWrite ((peerBase i n)+107) 1 = true)
    (done : Guard initial (resetCountState initial.pc (peerBase i n) (setLiveState initial.pc (peerBase i n) (update s 9 1 (sitePC initial.pc 22))))) :
    Total (Step c) (Audit c) (.body (.good n)) s (Inv l i book d code initial .leave) := by
  obtain ⟨h,ok,purpose,hit,addr,prior⟩ := w
  obtain ⟨path,pins,written⟩ := good_run o h addr hit guard grant clear writable done
  apply local_step path (by intro h; cases h)
  rw [Inv,peer_result purpose hit,if_pos ok]
  exact ⟨pins,.direct (prior.append written)⟩

end Discv5.RequestEnd.ARM64
