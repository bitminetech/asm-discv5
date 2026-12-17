import ImportedProofs.Discv5RequestEnd.ARM64CaptureRule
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

theorem retain_rule (o : Start l i book d code initial) (keep : ¬ dropPeer (i.peers n))
    (w : Inv l i book d code initial (.bad n) s)
    (guard : Guard initial s)
    (access : RecordAccess initial s l i n)
    (after : Guard initial (recorded initial.pc (peerBase i n) i.now (i.peers n).failures s))
    (read : (recorded initial.pc (peerBase i n) i.now (i.peers n).failures s).mem.canRead ((peerBase i n)+106) 1 = true) :
    Total (Step c) (Audit c) (.body (.bad n)) s (Inv l i book d code initial .leave) := by
  obtain ⟨h,err,purpose,hit,addr,data,byte,prior⟩ := w
  obtain ⟨head,mid,arg,next,written⟩ := record_run o h addr hit data byte guard access
  obtain ⟨tail,pins,same⟩ := dismissal_run o mid arg hit next after read
  rw [if_neg keep] at pins
  apply local_step (head.append tail) (by intro h; cases h)
  simp only [Inv,same]
  rw [peer_result purpose hit,if_neg (not_not_intro err),if_neg keep,List.append_nil]
  exact ⟨pins.toPinned,.direct (prior.append written)⟩

theorem evict_rule (o : Start l i book d code initial) (discard : dropPeer (i.peers n))
    (w : Inv l i book d code initial (.bad n) s)
    (guard : Guard initial s)
    (access : RecordAccess initial s l i n)
    (after : Guard initial (recorded initial.pc (peerBase i n) i.now (i.peers n).failures s))
    (read : (recorded initial.pc (peerBase i n) i.now (i.peers n).failures s).mem.canRead ((peerBase i n)+106) 1 = true) :
    Total (Step c) (Audit c) (.body (.bad n)) s (Inv l i book d code initial (.remove n)) := by
  obtain ⟨h,err,purpose,hit,addr,data,byte,prior⟩ := w
  obtain ⟨head,mid,arg,next,written⟩ := record_run o h addr hit data byte guard access
  obtain ⟨tail,pins,same⟩ := dismissal_run o mid arg hit next after read
  rw [if_pos discard] at pins
  apply local_step (head.append tail) (by intro h; cases h)
  simp only [Inv,same]
  exact ⟨pins,err,discard,purpose,hit,addr,next,prior.append written⟩

end Discv5.RequestEnd.ARM64
