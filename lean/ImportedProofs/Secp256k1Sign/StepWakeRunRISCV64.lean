import ImportedProofs.Secp256k1Sign.StepWakeFrameRISCV64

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

open LeanRV64D
open Discv5.RecordChange.RISCV64 (projection)

variable {root actions : Word} {h : BranchSite (placed s)} {m : RegisterMachine}

def WakeAccess (P : Word → Prop) (l : LinkLayout) (base root actions : Word)
    (i : Input) (s : CPU) (h : BranchSite (placed s)) (m : RegisterMachine) : Prop :=
  ∃ place : Bucket.RISCV64.Placement,
  Wakeup.RISCV64.Entry place i.capacity m (tailEntry l base true s).pc ∧
  Wakeup.RISCV64.statePointer place m = root ∧
  Action.RISCV64.buffer place m = actions ∧
  Action.RISCV64.capacity place m = i.capacity ∧
  WakeLoan P h.layout place m

def Woke (l : LinkLayout) (base root actions : Word)
    (i : Input) (s : CPU) (h : BranchSite (placed s)) (m : RegisterMachine) (t : CPU) : Prop :=
  ∃ place : Bucket.RISCV64.Placement,
  Wakeup.RISCV64.Entry place i.capacity m (tailEntry l base true s).pc ∧
  Wakeup.RISCV64.statePointer place m = root ∧
  Action.RISCV64.buffer place m = actions ∧
  Action.RISCV64.capacity place m = i.capacity ∧
  Wakeup.RISCV64.expected place m =
    i.wakeup (Action.RISCV64.used place m)
      (Wakeup.RISCV64.pingAt place m (Wakeup.RISCV64.statePointer place m))
      (Wakeup.RISCV64.refreshAt place m (Wakeup.RISCV64.statePointer place m))
      (Wakeup.RISCV64.requestsAt place m (Wakeup.RISCV64.statePointer place m + 233136) 32) ∧
  ∃ out tr, Wakeup.RISCV64.Completed (tailEntry l base true s).pc m out tr ∧
    Wakeup.RISCV64.Result place m out ∧ Wakeup.RISCV64.Safe place m out (tailEntry l base true s).pc tr ∧
    tr.length ≤ 554 ∧ Wakeup.RISCV64.FirstReturn m tr ∧ t = projection h.layout out (tailEntry l base true s)

theorem WakeAccess.run (g : WakeAccess P l base root actions i s h m)
    (jump : TailJump l base true s h m) :
    ∃ t, Woke l base root actions i s h m t ∧ TailFrame P base true s t := by
  obtain ⟨place,entry,node,queue,capacity,loan⟩ := g
  have eq := _root_.RISCV64.discv5_wakeup.equal
  obtain ⟨out,tr,run,bound,ret,_⟩ := eq.termination place i.capacity m (tailEntry l base true s).pc entry
  have result := eq.reference place i.capacity m (tailEntry l base true s).pc out tr entry run
  have abi := eq.abi place i.capacity m (tailEntry l base true s).pc out tr entry run
  have safe := eq.memorySafety place i.capacity m (tailEntry l base true s).pc out tr entry run
  refine ⟨projection h.layout out (tailEntry l base true s),⟨place,entry,node,queue,capacity,?_,out,tr,run,result,safe.1,bound,ret,rfl⟩,?_⟩
  · unfold Wakeup.RISCV64.expected
    rw [capacity]
    rfl
  · exact jump.entry.returned jump.view abi.1 abi.2.1 abi.2.2 (loan.keep jump.view safe.2)

end Discv5.Step.RISCV64
