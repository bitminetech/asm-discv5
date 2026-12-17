import ImportedProofs.Discv5RequestEnd.RISCV64Capture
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

theorem success_end (_o : Start p base l i book d code initial)
    (h : Pinned p base l code initial (sitePC base 31) s)
    (guard : Guard p base initial s) :
    BodyReplay base (link initial) s [mark base 31] (branchState s (sitePC base 68)) ∧
      Pinned p base l code initial (sitePC base 68) (branchState s (sitePC base 68)) := by
  exact ⟨success_exit guard h.pc,(Travel.branch _ _).pins h (read_put _ _ _)⟩

theorem removal_end (_o : Start p base l i book d code initial)
    (h : Pinned p base l code initial (sitePC base 44) s)
    (guard : Guard p base initial s) :
    BodyReplay base (link initial) s [mark base 44] (branchState s (sitePC base 68)) ∧
      Pinned p base l code initial (sitePC base 68) (branchState s (sitePC base 68)) := by
  exact ⟨removal_exit guard h.pc,(Travel.branch _ _).pins h (read_put _ _ _)⟩

def goodTrace (base q : Address) :=
  [mark base 28] ++ (setLiveTrace base q ++ (resetCountTrace base q ++ [mark base 31]))

theorem good_run (o : Start p base l i book d code initial) (h : Located p base l code initial (peerBase i n) (sitePC base 28) s)
    (baseAddr : i.nodes = l.state+2096) (hit : peer i = some n)
    (guard : Guard p base initial s)
    (set : Guard p base initial (advanceData s (sitePC base 29) .x5 1))
    (grant : ENREndpoint.RISCV64.OrdinaryWrite (put (advanceData s (sitePC base 29) .x5 1) .nextPC (fallPC base 29)) ((peerBase i n)+106) (p.physical ((peerBase i n)+106)) 1)
    (clear : Guard p base initial (setLiveState p base (peerBase i n) (advanceData s (sitePC base 29) .x5 1)))
    (writable : ENREndpoint.RISCV64.OrdinaryWrite (put (setLiveState p base (peerBase i n) (advanceData s (sitePC base 29) .x5 1)) .nextPC (fallPC base 30)) ((peerBase i n)+107) (p.physical ((peerBase i n)+107)) 1)
    (done : Guard p base initial (resetCountState p base (peerBase i n) (setLiveState p base (peerBase i n) (advanceData s (sitePC base 29) .x5 1)))) :
    let t := (branchState (resetCountState p base (peerBase i n) (setLiveState p base (peerBase i n) (advanceData s (sitePC base 29) .x5 1))) (sitePC base 68))
    BodyReplay base (link initial) s (goodTrace base (peerBase i n)) t ∧
      Pinned p base l code initial (sitePC base 68) t ∧
      Writes l (ramView p s) (ramView p t) (accepted i n) := by
  have small := (peer_bound hit).1
  have cell := o.node_cell (off := 106) (size := 1) baseAddr small (by decide) (by decide)
  have count := o.node_cell (off := 107) (size := 1) baseAddr small (by decide) (by decide)
  have first := one_run (guard _ (.refl s) rfl) h.pc
  have step := Travel.advance s (sitePC base 29) .x5 1 (by decide)
  have mid : Located p base l code initial (peerBase i n) (sitePC base 29) (advanceData s (sitePC base 29) .x5 1) :=
    ⟨step.pins h.toPinned (read_put _ _ _),
      (advance_other _ _ _ _ _ (by decide) (by decide) (by decide)).trans h.loc⟩
  have value : (advanceData s (sitePC base 29) .x5 1).regs.get? .x5 = some 1 :=
    (read_put_other _ _ _ _ (by decide)).trans (read_put _ _ _)
  obtain ⟨a,ha,wa⟩ := write_setLive o mid cell set value grant
  obtain ⟨b,hb,wb⟩ := write_resetCount o ha count clear writable
  obtain ⟨last,pins⟩ := success_end o hb.toPinned done
  exact ⟨first.append (a.append (b.append last)),pins,
    (write_byte o.space wa).append (write_byte o.space wb)⟩

end Discv5.RequestEnd.RISCV64
