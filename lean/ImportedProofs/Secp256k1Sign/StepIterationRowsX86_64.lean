import ImportedProofs.Secp256k1Sign.StepCommitLoanX86_64

namespace Discv5.Step.X86_64

open X86
open Zero.ARM64 (Within)
open Crypto.X86_64 (byteView byteView_read byteView_read64)

set_option maxRecDepth 50000
set_option maxHeartbeats 6200000

variable {l : LinkLayout} {base : Word} {s t : Cpu}

variable {i : Input} {es : List Event} {P : Word → Prop}

open Crypto.ChaCha20.X86_64 (execute)
open Crypto.Poly1305.X86_64 (DataGrants)
open EthLibPacket.Networking.Discv5 (NodeId)

variable {b : Stream} {p n : Nat} {e : Event} {node : NodeId} {sp work : Word} {A : Crypto.Baseline.Authority}

open Crypto.ARM64.Imported (DataAccess)
open Crypto.Poly1305.X86_64 (localAccesses)

variable {x v z : Cpu} {c : Command}

def continueRows (stack : Word) (loop target : Word) : ReadRows :=
  if target = loop then [] else callRows stack ++ [some []]

def iterationRows (it : Iteration) : ReadRows :=
  pollRows it.1.stack ++
    match it.2 with
    | none => []
    | some route =>
      issueRows it.1.stack route.item ++ List.replicate (route.ops.length - 5) (some []) ++
        continueRows it.1.stack it.1.pc route.target

theorem back_data (c : Command) (s : Cpu) :
    cursorData (backCode c) s = [some []] := rfl

theorem Selected.continuation (h : Selected l A base sp work s t node b p n e es)
    (sent : dispatch node b e = some c) (v : Cpu) :
    continueRows sp (base+610) t.rip =
      cursorData [branch l (commandEdge c)] t ++ cursorData (backCode c) v := by
  have target := h.data.target
  rw [sent] at target
  change t.rip = base + BitVec.ofNat 64 (site (commandEdge c)) at target
  have ne : t.rip ≠ base+610 := by
    rw [target]
    cases c <;> simp only [site,commandEdge] <;> bv_omega
  rw [continueRows,if_neg ne,back_data,call_data,h.stack]
  rfl

theorem Selected.skip_rows (h : Selected l A base sp work s t node b p n e es)
    (skip : dispatch node b e = none) :
    continueRows sp (base+610) t.rip = [] := by
  have target := h.data.target
  rw [skip] at target
  change t.rip = base+610 at target
  exact if_pos target

theorem LoopAt.last_rows (_h : LoopAt l A base sp work s b p n []) :
    iterationRows (watchPoll s (poll s),none) = cursorData loopCode s := by
  rw [poll_data]
  rfl

theorem LoopAt.next_rows (h : LoopAt l A base sp work s b p n (e :: es))
    (after : AfterPoll l A base sp work (poll s) b p n (e :: es)) :
    iterationRows (watchPoll s (poll s),some (watchRoute (poll s) t)) =
      cursorData loopCode s ++ (cursorData (dispatchOps (poll s)) (poll s) ++
        continueRows sp (base+610) t.rip) := by
  rw [dispatch_data _ after.live]
  simp only [iterationRows,watchPoll,watchRoute,poll_data,
    dispatchOps,List.length_append,h.pc,h.stack,after.stack]
  rw [show issue.length = 5 from rfl,Nat.add_sub_cancel_left]

end Discv5.Step.X86_64
