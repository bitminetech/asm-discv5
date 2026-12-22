import ImportedProofs.Secp256k1Sign.StepPeerVisitRISCV64
import ImportedProofs.Secp256k1Sign.StepPacketJointRISCV64
import ImportedProofs.Secp256k1Sign.StepChangeJointRISCV64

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

structure CallPoint where
  buffers : OnDatagram.Buffers
  caller : CPU
  machine : RegisterMachine

variable {a b : CallPoint} {c : Command} {size : Nat} {Q : Word → Prop}

def CallPoint.held (a : CallPoint) (P : Word → Prop) (n : Nat) := unread P a.caller n

structure Available (P : Word → Prop) (l : LinkLayout) (base : Word) (a : CallPoint)
    (c : Command) (size n : Nat) : Prop where
  args : Entered l base a.buffers c size (invoke l base c a.caller)
  handlers : HandlerAccess P l base a.buffers a.caller a.machine c size n

def Responded (P : Word → Prop) (l : LinkLayout) (base : Word) (a : CallPoint)
    (c : Command) (n : Nat) (t : CPU) :=
  Handled l base a.buffers a.caller a.machine c t ∧ HandlerFrame P base c a.caller t n

theorem Available.respond (h : Available P l base a c size n) :
    ∃ t, Responded P l base a c n t :=
  h.handlers.run h.args

section Packet
open OnDatagram.RISCV64

structure PacketInput (l : LinkLayout) (base : Word) (a : CallPoint) (i : OnDatagram.Input)
    {p : Parameters} (h : Invocation p) : Prop where
  buffers : p.buffers = a.buffers
  input : h.input = i
  link : h.runtime.link = l
  machine : h.runtime.entered = a.machine
  start : h.runtime.initial = invoke l base (.datagram i) a.caller

def PacketPublic (P Q : Word → Prop) (l : LinkLayout) (base : Word) (a b : CallPoint)
    (i : OnDatagram.Input) (n : Nat) :=
  ∃ p : Parameters, ∃ h k : Invocation p, PacketInput l base a i h ∧ PacketInput l base b i k ∧
    StepLoan h.ticket (a.held P n) ∧ StepLoan k.ticket (b.held Q n) ∧
    LoopPublic h.ticket k.ticket (a.held P n) (b.held Q n)

def PacketPair (l : LinkLayout) (base : Word) (a b : CallPoint) (i : OnDatagram.Input) (s t : CPU) :=
  ∃ p : Parameters, ∃ h k : Invocation p, PacketInput l base a i h ∧ PacketInput l base b i k ∧
    ∃ u v rest, Together h k u v rest ∧ Verified h u rest ∧ Verified k v rest ∧
      s = u.final ∧ t = v.final

variable {packet : OnDatagram.Input}

theorem PacketInput.returned {p : Parameters} {h : Invocation p} {u rest}
    (g : PacketInput l base a packet h) (entry : Available P l base a (.datagram packet) size n)
    (run : Verified h u rest)
    (keep : ∀ q, a.held P n q → u.final.mem.read8 q = h.runtime.initial.mem.read8 q) :
    Responded P l base a (.datagram packet) n u.final := by
  refine ⟨?_,?_⟩
  · show PacketRun l base a.buffers a.caller a.machine packet u.final
    exact ⟨p,g.buffers,h,g.input,g.link,g.machine,g.start,u,rest,run,rfl⟩
  · have ret := run.abi.1
    rw [g.start] at ret keep
    exact resume_handler entry.args ret keep

theorem PacketPublic.pair (same : PacketPublic P Q l base a b packet n)
    (one : Available P l base a (.datagram packet) size n)
    (two : Available Q l base b (.datagram packet) size n) :
    ∃ s t, Responded P l base a (.datagram packet) n s ∧
      Responded Q l base b (.datagram packet) n t ∧ PacketPair l base a b packet s t := by
  obtain ⟨p,h,k,first,second,left,right,pub⟩ := same
  obtain ⟨u,v,rest,both,x,y,keep,keep'⟩ := h.loop_pair k pub left right
  exact ⟨_,_,first.returned one x keep,second.returned two y keep',
    p,h,k,first,second,u,v,rest,both,x,y,rfl,rfl⟩

end Packet

end Discv5.Step.RISCV64
