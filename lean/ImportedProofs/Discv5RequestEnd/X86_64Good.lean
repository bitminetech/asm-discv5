import ImportedProofs.Discv5RequestEnd.X86_64Capture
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

theorem success_end (o : Start l i book d code initial)
    (h : Pinned l code initial (sitePC initial.rip 25) s)
    (guard : Guard initial s) :
    Replay initial.rip (continuation initial) s [event initial.rip 25] (s.setRip (sitePC initial.rip 60)) ∧
      Pinned l code initial (sitePC initial.rip 60) (s.setRip (sitePC initial.rip 60)) := by
  exact ⟨success_exit o.entry (h.cursor o guard) (o.valid 60) |>.1,⟨rfl,h.sp,h.work,h.fixed,h.live,h.frame,h.target,h.status⟩⟩

theorem removal_end (o : Start l i book d code initial)
    (h : Pinned l code initial (sitePC initial.rip 38) s)
    (guard : Guard initial s) :
    Replay initial.rip (continuation initial) s [event initial.rip 38] (s.setRip (sitePC initial.rip 60)) ∧
      Pinned l code initial (sitePC initial.rip 60) (s.setRip (sitePC initial.rip 60)) := by
  exact ⟨removal_exit o.entry (h.cursor o guard) (o.valid 60) |>.1,⟨rfl,h.sp,h.work,h.fixed,h.live,h.frame,h.target,h.status⟩⟩

def goodTrace (base q : Address) :=
  setLiveTrace base q ++ (resetCountTrace base q ++ [event base 25])

theorem good_run (o : Start l i book d code initial) (h : Located l code initial (peerBase i n) (sitePC initial.rip 23) s)
    (baseAddr : i.nodes = l.state+2096) (hit : peer i = some n)
    (guard : Guard initial s)
    (clear : Guard initial (setLiveState initial.rip (peerBase i n) s))
    (done : Guard initial (resetCountState initial.rip (peerBase i n) (setLiveState initial.rip (peerBase i n) s))) :
    let t := ((resetCountState initial.rip (peerBase i n) (setLiveState initial.rip (peerBase i n) s)).setRip (sitePC initial.rip 60))
    Replay initial.rip (continuation initial) s (goodTrace initial.rip (peerBase i n)) t ∧
      Pinned l code initial (sitePC initial.rip 60) t ∧
      Writes l (byteView s.mem) (byteView t.mem) (accepted i n) := by
  have small := (peer_bound hit).1
  have cell := o.node_cell (off := 106) (size := 1) baseAddr small (by decide) (by decide)
  have count := o.node_cell (off := 107) (size := 1) baseAddr small (by decide) (by decide)
  obtain ⟨a,ha,wa⟩ := write_setLive o h cell guard
  obtain ⟨b,hb,wb⟩ := write_resetCount o ha count clear
  obtain ⟨last,pins⟩ := success_end o hb.toPinned done
  exact ⟨a.append (b.append last),pins,
    (write_byte o.space wa).append (write_byte o.space wb)⟩

end Discv5.RequestEnd.X86_64
