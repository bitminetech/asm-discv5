import ImportedProofs.Secp256k1Sign.StepCallPointRISCV64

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

open RecordChange.RISCV64

variable {a b : CallPoint} {c : Command} {size : Nat} {Q : Word → Prop}

structure ChangeInput (l : LinkLayout) (base : Word) (a : CallPoint) (c : Command)
    {p : Parameters} (h : Invocation p) : Prop where
  root : rootPtr (invoke l base c a.caller) = a.buffers.state
  link : p.link = l
  argument : c.writes = some p.request.writes
  buffer : p.buffer = a.buffers.actions
  machine : h.runtime.entered = a.machine
  start : h.cpu = invoke l base c a.caller

def ChangePublic (P Q : Word → Prop) (l : LinkLayout) (base : Word) (a b : CallPoint)
    (c : Command) (n : Nat) :=
  ∃ p : Parameters, ∃ h : LoopCall p (a.held P n), ∃ k : LoopCall p (b.held Q n),
    ChangeInput l base a c h.call ∧ ChangeInput l base b c k.call ∧ Public h.call k.call

def ChangePair (l : LinkLayout) (base : Word) (a b : CallPoint) (c : Command) (s t : CPU) :=
  ∃ p : Parameters, ∃ h k : Invocation p, ChangeInput l base a c h ∧ ChangeInput l base b c k ∧
    ∃ u v, Ran h u ∧ Ran k v ∧ trace h u = trace k v ∧ SameOutput h k u v ∧
      s = returnedState u.last ∧ t = returnedState v.last

theorem ChangeInput.returned {p : Parameters} {h : Invocation p} {u}
    (g : ChangeInput l base a c h) (edge : commandEdge c = .change)
    (entry : Available P l base a c size n)
    (run : Ran h u) (effect : Agrees h u)
    (keep : ∀ q, a.held P n q → (returnedState u.last).mem.read8 q = h.cpu.mem.read8 q) :
    Responded P l base a c n (returnedState u.last) := by
  refine ⟨?_,?_⟩
  · have done : ChangeRun l base a.buffers a.caller a.machine c (returnedState u.last) :=
      ⟨g.root,p,g.link,g.argument,g.buffer,h,g.machine,g.start,u,run,effect,rfl⟩
    cases c <;> first | contradiction | exact done
  · have ret := run.returns.1.abi
    rw [g.start] at ret keep
    exact resume_handler entry.args ret keep

theorem ChangePublic.pair (same : ChangePublic P Q l base a b c n)
    (edge : commandEdge c = .change) (one : Available P l base a c size n)
    (two : Available Q l base b c size n) :
    ∃ s t, Responded P l base a c n s ∧
      Responded Q l base b c n t ∧ ChangePair l base a b c s t := by
  obtain ⟨p,h,k,first,second,pub⟩ := same
  obtain ⟨u,v,x,y,eq,agreement,agreement',out,keep,keep'⟩ := h.pair k pub
  exact ⟨_,_,first.returned edge one x agreement keep,second.returned edge two y agreement' keep',
    p,h.call,k.call,first,second,u,v,x,y,eq,out,rfl,rfl⟩

end Discv5.Step.RISCV64
