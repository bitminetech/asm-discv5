import ImportedProofs.Discv5RequestEnd.X86_64Found
namespace Discv5.RequestEnd.X86_64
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

variable {l : Layout} {i : Input} {book : LookupAdvance.Peers} {d : SendMessage.Input} {code : Address → Prop}
variable {initial s t : Cpu} {auth : MsgFinish.X86_64.Authority}
variable {k : Fin 4} {n : Nat} {q : Address}
open LookupStart (borrow reserve own top Bounds SaveFrame)
open LookupAdvance (StateAt Identified lookupArea lookup_inside LookupEdit)

variable {c : Driver l i book d code initial}

theorem success_rule (o : Start l i book d code initial) (ok : i.success ≠ 0)
    (w : Inv l i book d code initial (.capture n) s)
    (guard : Guard initial s)
    (test : Guard initial (finishCheckState initial.rip (peerBase i n) (captured initial.rip (peerBase i n) s))) :
    Total (Step c) (Audit auth c) (.body (.capture n)) s (Inv l i book d code initial (.good n)) := by
  obtain ⟨h,arg,purpose,hit,⟨r,data⟩,prior⟩ := w
  obtain ⟨path,pins,routing,byte,written⟩ :=
    capture_check o h arg data purpose hit guard test
  have pick : statusTarget i.success = 23 := by
    change i.success ≠ 0#64 at ok
    simp [statusTarget,ok]
  rw [pick] at pins
  exact local_step path (by intro h; cases h)
    ⟨pins,ok,purpose,hit,data.layout.nodes,prior.append written⟩

theorem failure_rule (o : Start l i book d code initial) (err : i.success = 0)
    (w : Inv l i book d code initial (.capture n) s)
    (guard : Guard initial s)
    (test : Guard initial (finishCheckState initial.rip (peerBase i n) (captured initial.rip (peerBase i n) s))) :
    Total (Step c) (Audit auth c) (.body (.capture n)) s (Inv l i book d code initial (.bad n)) := by
  obtain ⟨h,arg,purpose,hit,⟨r,data⟩,prior⟩ := w
  obtain ⟨path,pins,routing,byte,written⟩ :=
    capture_check o h arg data purpose hit guard test
  have pick : statusTarget i.success = 26 := by
    rw [err]; rfl
  rw [pick] at pins
  exact local_step path (by intro h; cases h)
    ⟨pins,err,purpose,hit,data.layout.nodes,routing,byte,prior.append written⟩

theorem good_rule (o : Start l i book d code initial)
    (w : Inv l i book d code initial (.good n) s)
    (guard : Guard initial s)
    (clear : Guard initial (setLiveState initial.rip (peerBase i n) s))
    (done : Guard initial (resetCountState initial.rip (peerBase i n) (setLiveState initial.rip (peerBase i n) s))) :
    Total (Step c) (Audit auth c) (.body (.good n)) s (Inv l i book d code initial .leave) := by
  obtain ⟨h,ok,purpose,hit,addr,prior⟩ := w
  obtain ⟨path,pins,written⟩ := good_run o h addr hit guard clear done
  apply local_step path (by intro h; cases h)
  rw [Inv,peer_result purpose hit,if_pos ok]
  exact ⟨pins,.direct (prior.append written)⟩

end Discv5.RequestEnd.X86_64
