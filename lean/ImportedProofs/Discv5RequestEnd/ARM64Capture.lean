import ImportedProofs.Discv5RequestEnd.Change
import ImportedProofs.Discv5RequestEnd.ARM64Fields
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

def captured (base q : Address) (s : State) :=
  update s 22 q (sitePC base 19)

theorem capture_peer (o : Start l i book d code initial)
    (h : Pinned l code initial (sitePC initial.pc 18) s)
    (arg : s.readReg64 (.gpr 0) = q) (guard : Guard initial s) :
    Replay initial.pc (continuation initial) s [mark initial.pc 18] (captured initial.pc q s) ∧
      Located l code initial q (sitePC initial.pc 19) (captured initial.pc q s) ∧ (captured initial.pc q s).mem = s.mem := by
  subst q
  have path := capture_run o.entry (h.cursor o guard)
  exact ⟨path.1,⟨⟨rfl,h.sp,h.work,h.fixed,h.live,h.frame,h.target,h.status⟩,rfl⟩,rfl⟩

def captureTrace (base q : Address) :=
  [mark base 18] ++ (finishCheckTrace base q ++ statusTrace base)

theorem capture_check {r : Fin 32} (o : Start l i book d code initial)
    (h : Pinned l code initial (sitePC initial.pc 18) s)
    (arg : s.readReg64 (.gpr 0) = (peerBase i n))
    (data : Released l i book d code r s.mem)
    (purpose : i.purpose = 2) (hit : peer i = some n)
    (guard : Guard initial s)
    (grant : s.mem.canWrite ((peerBase i n)+108) 1 = true)
    (test : Guard initial (finishCheckState initial.pc (peerBase i n) (captured initial.pc (peerBase i n) s))) :
    let u := (finishCheckState initial.pc (peerBase i n) (captured initial.pc (peerBase i n) s))
    let t := statusState initial.pc i.success u
    Replay initial.pc (continuation initial) s (captureTrace initial.pc (peerBase i n)) t ∧
      Located l code initial (peerBase i n) (sitePC initial.pc (statusTarget i.success)) t ∧
      Routing l i t.mem ∧ t.mem.read8 (peerBase i n+107) = (i.peers n).failures ∧
      Writes l s.mem t.mem [finished i n] := by
  obtain ⟨first,mid,same⟩ := capture_peer o h arg guard
  have cell := o.node_cell (off := 108) (size := 1) data.layout.nodes (peer_bound hit).1 (by decide) (by decide)
  obtain ⟨second,next,write⟩ := write_finishCheck o mid cell guard grant
  obtain ⟨last,pins,frame⟩ := test_status o next test
  rw [same] at write
  refine ⟨first.append (second.append last),pins,?_⟩
  rw [frame]
  exact data.finish purpose hit write

end Discv5.RequestEnd.ARM64
