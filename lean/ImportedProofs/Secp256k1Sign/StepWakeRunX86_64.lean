import ImportedProofs.Secp256k1Sign.StepWakeFrameX86_64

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


variable {root actions : Word}

def WakeAccess (P : Word → Prop) (l : LinkLayout) (base root actions : Word)
    (i : Input) (s : Cpu) : Prop :=
  ∃ grants : Wakeup.X86_64.Grants,
  Wakeup.X86_64.Entry grants i.capacity (tailEntry l base true s) ∧
  Wakeup.X86_64.statePointer (tailEntry l base true s) = root ∧
  Action.X86_64.buffer (tailEntry l base true s) = actions ∧
  Action.X86_64.capacity (tailEntry l base true s) = i.capacity ∧
  (∀ q, P q → ∀ k < 8, q ≠ s.regs.rsp-8 + BitVec.ofNat 64 k) ∧
  WakeLoan P (tailEntry l base true s)

def Woke (l : LinkLayout) (base root actions : Word)
    (i : Input) (s : Cpu) (t : Cpu) : Prop :=
  ∃ grants : Wakeup.X86_64.Grants,
  Wakeup.X86_64.Entry grants i.capacity (tailEntry l base true s) ∧
  Wakeup.X86_64.statePointer (tailEntry l base true s) = root ∧
  Action.X86_64.buffer (tailEntry l base true s) = actions ∧
  Action.X86_64.capacity (tailEntry l base true s) = i.capacity ∧
  Wakeup.X86_64.expected (tailEntry l base true s) =
    i.wakeup (Action.X86_64.used (tailEntry l base true s))
      (Wakeup.X86_64.pingTime (tailEntry l base true s)) (Wakeup.X86_64.refreshTime (tailEntry l base true s))
      (Wakeup.X86_64.requests (tailEntry l base true s)) ∧
  ∃ out tr, Wakeup.X86_64.Completed (tailEntry l base true s) out tr ∧
    Wakeup.X86_64.Result (tailEntry l base true s) out ∧ Wakeup.X86_64.Safe grants (tailEntry l base true s) tr ∧
    tr.length ≤ 352 ∧ Wakeup.X86_64.FirstReturn (tailEntry l base true s) tr ∧ t = out

theorem WakeAccess.run (g : WakeAccess P l base root actions i s)
    (jump : TailJump l A base true s) :
    ∃ t, Woke l base root actions i s t ∧ TailFrame P base true s t := by
  obtain ⟨grants,entry,node,queue,capacity,off,loan⟩ := g
  have eq := _root_.X86_64.discv5_wakeup.equal
  obtain ⟨out,tr,run,bound,ret,_⟩ := eq.termination grants i.capacity (tailEntry l base true s) entry
  have result := eq.reference grants i.capacity (tailEntry l base true s) out tr entry run
  have abi := eq.abi grants i.capacity (tailEntry l base true s) out tr entry run
  have safe := eq.memorySafety grants i.capacity (tailEntry l base true s) out tr entry run
  refine ⟨out,⟨grants,entry,node,queue,capacity,?_,out,tr,run,result,safe,bound,ret,rfl⟩,?_⟩
  · unfold Wakeup.X86_64.expected
    rw [capacity]
    rfl
  · exact jump.entry.returned abi.2.1 abi.2.2.1 (abi.2.2.2 .r13 (by decide)) abi.1 off (loan.keep result)

end Discv5.Step.X86_64
