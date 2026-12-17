import ImportedProofs.Discv5RequestEnd.Change
import ImportedProofs.Discv5RequestEnd.X86_64Fields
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

def captured (base q : Address) (s : Cpu) :=
  movePC s .r13 q (sitePC base 20)

theorem capture_peer (o : Start l i book d code initial)
    (h : Pinned l code initial (sitePC initial.rip 19) s)
    (arg : s.regs.rax = q) (guard : Guard initial s) :
    Replay initial.rip (continuation initial) s [event initial.rip 19] (captured initial.rip q s) ∧
      Located l code initial q (sitePC initial.rip 20) (captured initial.rip q s) ∧ (byteView (captured initial.rip q s).mem) = (byteView s.mem) := by
  subst q
  have path := capture_run o.entry (h.cursor o guard)
  exact ⟨path.1,⟨⟨rfl,h.sp,h.work,h.fixed,h.live,h.frame,h.target,h.status⟩,rfl⟩,rfl⟩

def captureTrace (base q : Address) :=
  [event base 19] ++ (finishCheckTrace base q ++ statusTrace base)

theorem capture_check {r : Fin 32} (o : Start l i book d code initial)
    (h : Pinned l code initial (sitePC initial.rip 19) s)
    (arg : s.regs.rax = (peerBase i n))
    (data : Released l i book d code r (byteView s.mem))
    (purpose : i.purpose = 2) (hit : peer i = some n)
    (guard : Guard initial s)
    (test : Guard initial (finishCheckState initial.rip (peerBase i n) (captured initial.rip (peerBase i n) s))) :
    let u := (finishCheckState initial.rip (peerBase i n) (captured initial.rip (peerBase i n) s))
    let t := statusState initial.rip i.success u
    Replay initial.rip (continuation initial) s (captureTrace initial.rip (peerBase i n)) t ∧
      Located l code initial (peerBase i n) (sitePC initial.rip (statusTarget i.success)) t ∧
      Routing l i (byteView t.mem) ∧ (byteView t.mem).read8 (peerBase i n+107) = (i.peers n).failures ∧
      Writes l (byteView s.mem) (byteView t.mem) [finished i n] := by
  obtain ⟨first,mid,same⟩ := capture_peer o h arg guard
  have cell := o.node_cell (off := 108) (size := 1) data.layout.nodes (peer_bound hit).1 (by decide) (by decide)
  obtain ⟨second,next,write⟩ := write_finishCheck o mid cell guard
  obtain ⟨last,pins,frame⟩ := test_status o next test
  rw [same] at write
  refine ⟨first.append (second.append last),pins,?_⟩
  rw [frame]
  exact data.finish purpose hit write

end Discv5.RequestEnd.X86_64
