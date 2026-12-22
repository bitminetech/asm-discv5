import ImportedProofs.Secp256k1Sign.StepWakeFrameARM64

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


variable {root actions : Word}

def WakeAccess (P : Word → Prop) (l : LinkLayout) (base root actions : Word)
    (i : Input) (s : State) : Prop :=
  Wakeup.ARM64.Entry i.capacity (tailEntry l base true s) ∧
  Wakeup.ARM64.statePointer (tailEntry l base true s) = root ∧
  Action.ARM64.buffer (tailEntry l base true s) = actions ∧
  Action.ARM64.capacity (tailEntry l base true s) = i.capacity ∧
  WakeLoan P (tailEntry l base true s)

def Woke (l : LinkLayout) (base root actions : Word)
    (i : Input) (s : State) (t : State) : Prop :=
  Wakeup.ARM64.Entry i.capacity (tailEntry l base true s) ∧
  Wakeup.ARM64.statePointer (tailEntry l base true s) = root ∧
  Action.ARM64.buffer (tailEntry l base true s) = actions ∧
  Action.ARM64.capacity (tailEntry l base true s) = i.capacity ∧
  Wakeup.ARM64.expected (tailEntry l base true s) =
    i.wakeup (Action.ARM64.used (tailEntry l base true s))
      (Wakeup.ARM64.pingTime (tailEntry l base true s)) (Wakeup.ARM64.refreshTime (tailEntry l base true s))
      (Wakeup.ARM64.requests (tailEntry l base true s)) ∧
  ∃ out tr, Wakeup.ARM64.Completed (tailEntry l base true s) out tr ∧
    Wakeup.ARM64.Result (tailEntry l base true s) out ∧ Wakeup.ARM64.Safe (tailEntry l base true s) out tr ∧
    tr.length ≤ 424 ∧ Wakeup.ARM64.FirstReturn (tailEntry l base true s) tr ∧ t = out

theorem WakeAccess.run (g : WakeAccess P l base root actions i s)
    (jump : TailJump l base true s) :
    ∃ t, Woke l base root actions i s t ∧ TailFrame P base true s t := by
  obtain ⟨entry,node,queue,capacity,loan⟩ := g
  have eq := _root_.ARM64.discv5_wakeup.equal
  obtain ⟨out,tr,run,bound,ret,_⟩ := eq.termination i.capacity (tailEntry l base true s) entry
  have result := eq.reference i.capacity (tailEntry l base true s) out tr entry run
  have abi := eq.abi i.capacity (tailEntry l base true s) out tr entry run
  have safe := eq.memorySafety i.capacity (tailEntry l base true s) out tr entry run
  refine ⟨out,⟨entry,node,queue,capacity,?_,out,tr,run,result,safe,bound,ret,rfl⟩,?_⟩
  · unfold Wakeup.ARM64.expected
    rw [capacity]
    rfl
  · exact jump.entry.returned abi.2.1 abi.2.2.1 (abi.2.2.2 22 (by decide) (by decide)) abi.1 (loan.keep result)

end Discv5.Step.ARM64
