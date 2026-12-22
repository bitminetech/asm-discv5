import ImportedProofs.Secp256k1Sign.StepCommitLoanRISCV64

namespace Discv5.Step.RISCV64

open Crypto.RISCV64 Crypto.RISCV64.SailPort
open Zero.ARM64 (Within)
open Discv5.RecordBuild.RISCV64 (ordinary)

set_option maxRecDepth 50000
set_option maxHeartbeats 6200000

variable {l : LinkLayout} {base : Word} {s t : CPU}

variable {i : Input} {es : List Event} {P : Word → Prop}

open Discv5.LogDistance.RISCV64 (Site)
open EthLibPacket.Networking.Discv5 (NodeId)

variable {b : Stream} {p n : Nat} {e : Event} {node : NodeId} {sp work : Word}


variable {x v z : CPU} {c : Command}

def continueRows (loop target : Word) : ReadRows :=
  if target = loop then [] else callRows ++ [[]]

def iterationRows (it : Iteration) : ReadRows :=
  pollRows ++
    match it.2 with
    | none => []
    | some route =>
      issueRows route.item ++ List.replicate (route.ops.length - 6) ([]) ++
        continueRows it.1.pc route.target

theorem back_data (c : Command) (s : CPU) :
    cursorData ((backCode c).map ordinary) s = [[]] := rfl

theorem Selected.continuation (h : Selected l base sp work s t node b p n e es)
    (sent : dispatch node b e = some c) (v : CPU) :
    continueRows (base+444) t.pc =
      [[]] ++ cursorData ((backCode c).map ordinary) v := by
  have target := h.data.target
  rw [sent] at target
  change t.pc = base + BitVec.ofNat 64 (site (commandEdge c)) at target
  have ne : t.pc ≠ base+444 := by
    rw [target]
    cases c <;> simp only [site,commandEdge] <;> bv_omega
  rw [continueRows,if_neg ne,back_data]
  rfl

theorem Selected.skip_rows (h : Selected l base sp work s t node b p n e es)
    (skip : dispatch node b e = none) :
    continueRows (base+444) t.pc = [] := by
  have target := h.data.target
  rw [skip] at target
  change t.pc = base+444 at target
  exact if_pos target

theorem LoopAt.last_rows (_h : LoopAt l base sp work s b p n []) :
    iterationRows (watchPoll s (poll s),none) = cursorData (loopCode.map ordinary) s := by
  rw [poll_data]
  rfl

theorem LoopAt.next_rows (h : LoopAt l base sp work s b p n (e :: es))
    (_after : AfterPoll l base sp work (poll s) b p n (e :: es)) :
    iterationRows (watchPoll s (poll s),some (watchRoute (poll s) t)) =
      cursorData (loopCode.map ordinary) s ++ (cursorData (dispatchOps (poll s)) (poll s) ++
        continueRows (base+444) t.pc) := by
  rw [dispatch_data]
  simp only [iterationRows,watchPoll,watchRoute,poll_data,
    dispatchOps,List.length_append,h.pc]
  rw [show (issue.map ordinary).length = 6 from rfl,Nat.add_sub_cancel_left]

end Discv5.Step.RISCV64
