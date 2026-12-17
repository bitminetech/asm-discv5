import ImportedProofs.Discv5RequestEnd.Change
import ImportedProofs.Discv5RequestEnd.RISCV64Fields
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

def captured (base q : Address) (s : Machine) :=
  advanceData s (sitePC base 26) .x20 q

theorem capture_peer (_o : Start p base l i book d code initial)
    (h : Pinned p base l code initial (sitePC base 25) s)
    (arg : s.regs.get? .x10 = some q) (guard : Guard p base initial s) :
    BodyReplay base (link initial) s [mark base 25] (captured base q s) ∧
      Located p base l code initial q (sitePC base 26) (captured base q s) ∧ (ramView p (captured base q s)) = (ramView p s) := by
  have path := capture_run (guard _ (.refl s) rfl) h.pc arg
  have move : Travel s (captured base q s) := Travel.advance _ _ _ _ (by decide)
  exact ⟨path,⟨move.pins h (read_put _ _ _),(read_put_other _ _ _ _ (by decide)).trans
    (read_put _ _ _)⟩,move.data p⟩

def captureTrace (base q : Address) :=
  [mark base 25] ++ (finishCheckTrace base q ++ statusTrace base)

theorem capture_check {r : Fin 32} (o : Start p base l i book d code initial)
    (h : Pinned p base l code initial (sitePC base 25) s)
    (arg : s.regs.get? .x10 = some (peerBase i n))
    (data : Released l i book d code r (ramView p s))
    (purpose : i.purpose = 2) (hit : peer i = some n)
    (guard : Guard p base initial s)
    (access : Guard p base initial (captured base (peerBase i n) s))
    (grant : ENREndpoint.RISCV64.OrdinaryWrite (put (captured base (peerBase i n) s) .nextPC (fallPC base 26)) ((peerBase i n)+108) (p.physical ((peerBase i n)+108)) 1)
    (test : Guard p base initial (finishCheckState p base (peerBase i n) (captured base (peerBase i n) s))) :
    let u := (finishCheckState p base (peerBase i n) (captured base (peerBase i n) s))
    let t := statusState base i.success u
    BodyReplay base (link initial) s (captureTrace base (peerBase i n)) t ∧
      Located p base l code initial (peerBase i n) (sitePC base (statusTarget i.success)) t ∧
      Routing l i (ramView p t) ∧ (ramView p t).read8 (peerBase i n+107) = (i.peers n).failures ∧
      Writes l (ramView p s) (ramView p t) [finished i n] := by
  obtain ⟨first,mid,same⟩ := capture_peer o h arg guard
  have cell := o.node_cell (off := 108) (size := 1) data.layout.nodes (peer_bound hit).1 (by decide) (by decide)
  obtain ⟨second,next,write⟩ := write_finishCheck o mid cell access grant
  obtain ⟨last,pins,frame⟩ := test_status o next test
  rw [same] at write
  refine ⟨first.append (second.append last),pins,?_⟩
  rw [frame]
  exact data.finish purpose hit write

end Discv5.RequestEnd.RISCV64
