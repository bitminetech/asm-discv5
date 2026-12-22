import ImportedProofs.Secp256k1Sign.StepCommitLoanARM64

namespace Discv5.Step.ARM64

open Arm64 Crypto.ARM64.Imported
open Zero.ARM64 (Within)

set_option maxRecDepth 50000
set_option maxHeartbeats 6200000

variable {l : LinkLayout} {base : Word} {s t : State}

variable {i : Input} {es : List Event} {P : Word → Prop}

open Crypto.HMACSHA256.ARM64 (decodedEvents)
open EthLibPacket.Networking.Discv5 (NodeId)

variable {b : Stream} {p n : Nat} {e : Event} {node : NodeId} {sp work : Word}


variable {x v z : State} {c : Command}

def continueRows (loop target : Word) : ReadRows :=
  if target = loop then [] else callRows ++ [[]]

def iterationRows (it : Iteration) : ReadRows :=
  pollRows ++
    match it.2 with
    | none => []
    | some route =>
      issueRows route.item ++ List.replicate (route.ops.length - 6) ([]) ++
        continueRows it.1.pc route.target

theorem back_data (c : Command) (s : State) :
    cursorData (backCode c) s = [[]] := rfl

theorem Selected.continuation (h : Selected l base sp work s t node b p n e es)
    (sent : dispatch node b e = some c) (v : State) :
    continueRows (base+560) t.pc =
      cursorData [branch l (commandEdge c)] t ++ cursorData (backCode c) v := by
  have target := h.data.target
  rw [sent] at target
  change t.pc = base + BitVec.ofNat 64 (site (commandEdge c)) at target
  have ne : t.pc ≠ base+560 := by
    rw [target]
    cases c <;> simp only [site,commandEdge] <;> bv_omega
  rw [continueRows,if_neg ne,back_data,call_data]
  rfl

theorem Selected.skip_rows (h : Selected l base sp work s t node b p n e es)
    (skip : dispatch node b e = none) :
    continueRows (base+560) t.pc = [] := by
  have target := h.data.target
  rw [skip] at target
  change t.pc = base+560 at target
  exact if_pos target

theorem LoopAt.last_rows (_h : LoopAt l base sp work s b p n []) :
    iterationRows (watchPoll s (poll s),none) = cursorData loopCode s := by
  rw [poll_data]
  rfl

theorem LoopAt.next_rows (h : LoopAt l base sp work s b p n (e :: es))
    (_after : AfterPoll l base sp work (poll s) b p n (e :: es)) :
    iterationRows (watchPoll s (poll s),some (watchRoute (poll s) t)) =
      cursorData loopCode s ++ (cursorData (dispatchOps (poll s)) (poll s) ++
        continueRows (base+560) t.pc) := by
  rw [dispatch_data]
  simp only [iterationRows,watchPoll,watchRoute,poll_data,
    dispatchOps,List.length_append,h.pc]
  rw [show issue.length = 6 from rfl,Nat.add_sub_cancel_left]

end Discv5.Step.ARM64
