import ImportedProofs.Discv5RequestEnd.RISCV64Decide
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

def dismissal (base : Address) (p : Peer) (s : Machine) :=
  let u := tested base p.live s
  if p.live = 0 then u else thresholdState base p.failures u

def dismissalTrace (base q : Address) (p : Peer) :=
  testedTrace base q ++ if p.live = 0 then [] else thresholdTrace base

theorem dismissal_run (o : Start p base l i book d code initial)
    (h : Located p base l code initial (peerBase i n) (sitePC base 37) s)
    (arg : s.regs.get? .x5 = some (raised (i.peers n).failures))
    (hit : peer i = some n)
    (data : Routing l i (ramView p s))
    (guard : Guard p base initial s)
    (read : ByteRead p (put s .nextPC (fallPC base 37)) ((peerBase i n)+106))
    (limit : (i.peers n).live ≠ 0 → Guard p base initial (tested base (i.peers n).live s)) :
    let t := dismissal base (i.peers n) s
    BodyReplay base (link initial) s (dismissalTrace base (peerBase i n) (i.peers n)) t ∧
      Located p base l code initial (peerBase i n) (sitePC base (if dropPeer (i.peers n) then 41 else 68)) t ∧
      (ramView p t) = (ramView p s) := by
  obtain ⟨first,mid,reg,same⟩ := test_life o h arg (data.live n (peer_bound hit).1) guard read
  dsimp only [dismissal,dismissalTrace]
  by_cases dead : (i.peers n).live = 0
  · have discard : dropPeer (i.peers n) := Or.inl dead
    rw [if_pos dead] at mid
    rw [if_pos dead,if_pos dead,if_pos discard,List.append_nil]
    exact ⟨first,mid,same⟩
  · rw [if_neg dead] at mid
    obtain ⟨last,done,after⟩ := test_limit o mid reg (limit dead)
    have address : thresholdTarget (i.peers n).failures =
        if dropPeer (i.peers n) then 41 else 68 := by
      simp only [thresholdTarget,thresholdJump,decide_eq_true_eq,dropPeer,dead,false_or]
      split <;> split <;> first | rfl | omega
    rw [address] at done
    rw [if_neg dead,if_neg dead]
    exact ⟨first.append last,done,after.trans same⟩

end Discv5.RequestEnd.RISCV64
