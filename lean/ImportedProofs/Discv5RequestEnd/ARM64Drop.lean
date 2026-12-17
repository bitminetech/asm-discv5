import ImportedProofs.Discv5RequestEnd.ARM64Decide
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

def dismissal (base : Address) (p : Peer) (s : State) :=
  let u := tested base p.live s
  if p.live = 0 then u else thresholdState base p.failures u

def dismissalTrace (base q : Address) (p : Peer) :=
  testedTrace base q ++ if p.live = 0 then [] else thresholdTrace base

theorem dismissal_run (o : Start l i book d code initial)
    (h : Located l code initial (peerBase i n) (sitePC initial.pc 30) s)
    (arg : s.readReg64 (.gpr 9) = (raised (i.peers n).failures))
    (hit : peer i = some n)
    (data : Routing l i s.mem)
    (guard : Guard initial s)
    (read : s.mem.canRead ((peerBase i n)+106) 1 = true) :
    let t := dismissal initial.pc (i.peers n) s
    Replay initial.pc (continuation initial) s (dismissalTrace initial.pc (peerBase i n) (i.peers n)) t ∧
      Located l code initial (peerBase i n) (sitePC initial.pc (if dropPeer (i.peers n) then 34 else 64)) t ∧
      t.mem = s.mem := by
  obtain ⟨first,mid,reg,same⟩ := test_life o h arg (data.live n (peer_bound hit).1) guard read
  dsimp only [dismissal,dismissalTrace]
  by_cases dead : (i.peers n).live = 0
  · have discard : dropPeer (i.peers n) := Or.inl dead
    rw [if_pos dead] at mid
    rw [if_pos dead,if_pos dead,if_pos discard,List.append_nil]
    exact ⟨first,mid,same⟩
  · rw [if_neg dead] at mid
    obtain ⟨last,done,after⟩ := test_limit o mid reg guard
    have address : thresholdTarget (i.peers n).failures =
        if dropPeer (i.peers n) then 34 else 64 := by
      simp only [thresholdTarget,thresholdJump,decide_eq_true_eq,dropPeer,dead,false_or]
      split <;> split <;> first | rfl | omega
    rw [address] at done
    rw [if_neg dead,if_neg dead]
    exact ⟨first.append last,done,after.trans same⟩

end Discv5.RequestEnd.ARM64
