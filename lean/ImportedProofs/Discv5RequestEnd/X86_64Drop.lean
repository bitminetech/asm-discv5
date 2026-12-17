import ImportedProofs.Discv5RequestEnd.X86_64Decide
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

def dismissal (base : Address) (p : Peer) (s : Cpu) :=
  let u := tested base p.live s
  if p.live = 0 then u else thresholdState base p.failures u

def dismissalTrace (base q : Address) (p : Peer) :=
  testedTrace base q ++ if p.live = 0 then [] else thresholdTrace base

theorem dismissal_run (o : Start l i book d code initial)
    (h : Located l code initial (peerBase i n) (sitePC initial.rip 31) s)
    (arg : s.regs.rax = (raised (i.peers n).failures))
    (hit : peer i = some n)
    (data : Routing l i (byteView s.mem))
    (guard : Guard initial s) :
    let t := dismissal initial.rip (i.peers n) s
    Replay initial.rip (continuation initial) s (dismissalTrace initial.rip (peerBase i n) (i.peers n)) t ∧
      Located l code initial (peerBase i n) (sitePC initial.rip (if dropPeer (i.peers n) then 35 else 60)) t ∧
      (byteView t.mem) = (byteView s.mem) := by
  obtain ⟨first,mid,reg,same⟩ := test_life o h arg (data.live n (peer_bound hit).1) guard
  dsimp only [dismissal,dismissalTrace]
  by_cases dead : (i.peers n).live = 0
  · have discard : dropPeer (i.peers n) := Or.inl dead
    rw [if_pos dead] at mid
    rw [if_pos dead,if_pos dead,if_pos discard,List.append_nil]
    exact ⟨first,mid,same⟩
  · rw [if_neg dead] at mid
    obtain ⟨last,done,after⟩ := test_limit o mid reg guard
    have address : thresholdTarget (i.peers n).failures =
        if dropPeer (i.peers n) then 35 else 60 := by
      simp only [thresholdTarget,thresholdJump,decide_eq_true_eq,dropPeer,dead,false_or]
      split <;> split <;> first | rfl | omega
    rw [address] at done
    rw [if_neg dead,if_neg dead]
    exact ⟨first.append last,done,after.trans same⟩

end Discv5.RequestEnd.X86_64
