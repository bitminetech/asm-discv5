import ImportedProofs.Discv5RequestEnd.RISCV64CaptureRule
noncomputable section

namespace Discv5.RequestEnd.RISCV64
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

variable {l : Layout} {i : Input} {book : LookupAdvance.Peers} {d : SendMessage.Input} {code : Address → Prop}
variable {initial s t : Machine} {p : Placement} {base : Address}
variable {k : Fin 4} {n : Nat} {q : Address}
open LookupStart (borrow reserve own top Bounds SaveFrame)
open LookupAdvance (StateAt Identified lookupArea lookup_inside LookupEdit)

variable {c : Driver p base l i book d code initial}

theorem retain_rule (o : Start p base l i book d code initial) (keep : ¬ dropPeer (i.peers n))
    (w : Inv p base l i book d code initial (.bad n) s)
    (guard : Guard p base initial s)
    (access : RecordAccess p base initial s l i n)
    (after : Guard p base initial (recorded p base (peerBase i n) i.now (i.peers n).failures s))
    (read : ByteRead p (put (recorded p base (peerBase i n) i.now (i.peers n).failures s) .nextPC (fallPC base 37)) ((peerBase i n)+106))
    (limit : (i.peers n).live ≠ 0 → Guard p base initial (tested base (i.peers n).live (recorded p base (peerBase i n) i.now (i.peers n).failures s))) :
    Total (Step c) (Audit c) (.body (.bad n)) s (Inv p base l i book d code initial .leave) := by
  obtain ⟨h,err,purpose,hit,addr,data,byte,prior⟩ := w
  obtain ⟨head,mid,arg,next,written⟩ := record_run o h addr hit data byte guard access
  obtain ⟨tail,pins,same⟩ := dismissal_run o mid arg hit next after read limit
  rw [if_neg keep] at pins
  apply local_step (head.append tail) (by intro h; cases h)
  simp only [Inv,same]
  rw [peer_result purpose hit,if_neg (not_not_intro err),if_neg keep,List.append_nil]
  exact ⟨pins.toPinned,.direct (prior.append written)⟩

theorem evict_rule (o : Start p base l i book d code initial) (discard : dropPeer (i.peers n))
    (w : Inv p base l i book d code initial (.bad n) s)
    (guard : Guard p base initial s)
    (access : RecordAccess p base initial s l i n)
    (after : Guard p base initial (recorded p base (peerBase i n) i.now (i.peers n).failures s))
    (read : ByteRead p (put (recorded p base (peerBase i n) i.now (i.peers n).failures s) .nextPC (fallPC base 37)) ((peerBase i n)+106))
    (limit : (i.peers n).live ≠ 0 → Guard p base initial (tested base (i.peers n).live (recorded p base (peerBase i n) i.now (i.peers n).failures s))) :
    Total (Step c) (Audit c) (.body (.bad n)) s (Inv p base l i book d code initial (.remove n)) := by
  obtain ⟨h,err,purpose,hit,addr,data,byte,prior⟩ := w
  obtain ⟨head,mid,arg,next,written⟩ := record_run o h addr hit data byte guard access
  obtain ⟨tail,pins,same⟩ := dismissal_run o mid arg hit next after read limit
  rw [if_pos discard] at pins
  apply local_step (head.append tail) (by intro h; cases h)
  simp only [Inv,same]
  exact ⟨pins,err,discard,purpose,hit,addr,next,prior.append written⟩

end Discv5.RequestEnd.RISCV64
