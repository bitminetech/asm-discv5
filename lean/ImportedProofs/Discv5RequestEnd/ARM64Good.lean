import ImportedProofs.Discv5RequestEnd.ARM64Capture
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

theorem success_end (o : Start l i book d code initial)
    (h : Pinned l code initial (sitePC initial.pc 24) s)
    (guard : Guard initial s) :
    Replay initial.pc (continuation initial) s [mark initial.pc 24] (s.setPC (sitePC initial.pc 64)) ∧
      Pinned l code initial (sitePC initial.pc 64) (s.setPC (sitePC initial.pc 64)) := by
  exact ⟨success_exit o.entry (h.cursor o guard) |>.1,⟨rfl,h.sp,h.work,h.fixed,h.live,h.frame,h.target,h.status⟩⟩

theorem removal_end (o : Start l i book d code initial)
    (h : Pinned l code initial (sitePC initial.pc 37) s)
    (guard : Guard initial s) :
    Replay initial.pc (continuation initial) s [mark initial.pc 37] (s.setPC (sitePC initial.pc 64)) ∧
      Pinned l code initial (sitePC initial.pc 64) (s.setPC (sitePC initial.pc 64)) := by
  exact ⟨removal_exit o.entry (h.cursor o guard) |>.1,⟨rfl,h.sp,h.work,h.fixed,h.live,h.frame,h.target,h.status⟩⟩

def goodTrace (base q : Address) :=
  [mark base 21] ++ (setLiveTrace base q ++ (resetCountTrace base q ++ [mark base 24]))

theorem good_run (o : Start l i book d code initial) (h : Located l code initial (peerBase i n) (sitePC initial.pc 21) s)
    (baseAddr : i.nodes = l.state+2096) (hit : peer i = some n)
    (guard : Guard initial s)
    (grant : (update s 9 1 (sitePC initial.pc 22)).mem.canWrite ((peerBase i n)+106) 1 = true)
    (clear : Guard initial (setLiveState initial.pc (peerBase i n) (update s 9 1 (sitePC initial.pc 22))))
    (writable : (setLiveState initial.pc (peerBase i n) (update s 9 1 (sitePC initial.pc 22))).mem.canWrite ((peerBase i n)+107) 1 = true)
    (done : Guard initial (resetCountState initial.pc (peerBase i n) (setLiveState initial.pc (peerBase i n) (update s 9 1 (sitePC initial.pc 22))))) :
    let t := ((resetCountState initial.pc (peerBase i n) (setLiveState initial.pc (peerBase i n) (update s 9 1 (sitePC initial.pc 22)))).setPC (sitePC initial.pc 64))
    Replay initial.pc (continuation initial) s (goodTrace initial.pc (peerBase i n)) t ∧
      Pinned l code initial (sitePC initial.pc 64) t ∧
      Writes l s.mem t.mem (accepted i n) := by
  have small := (peer_bound hit).1
  have cell := o.node_cell (off := 106) (size := 1) baseAddr small (by decide) (by decide)
  have count := o.node_cell (off := 107) (size := 1) baseAddr small (by decide) (by decide)
  have first := (one_run o.entry (h.toPinned.cursor o guard)).1
  have mid : Located l code initial (peerBase i n) (sitePC initial.pc 22) (update s 9 1 (sitePC initial.pc 22)) :=
    ⟨⟨rfl,h.sp,h.work,h.fixed,h.live,h.frame,h.target,h.status⟩,h.loc⟩
  obtain ⟨a,ha,wa⟩ := write_setLive o mid cell guard rfl grant
  obtain ⟨b,hb,wb⟩ := write_resetCount o ha count clear writable
  obtain ⟨last,pins⟩ := success_end o hb.toPinned done
  exact ⟨first.append (a.append (b.append last)),pins,
    (write_byte o.space wa).append (write_byte o.space wb)⟩

end Discv5.RequestEnd.ARM64
