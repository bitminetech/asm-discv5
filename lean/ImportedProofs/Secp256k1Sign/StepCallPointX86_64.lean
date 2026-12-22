import ImportedProofs.Secp256k1Sign.StepPeerVisitX86_64
import ImportedProofs.Secp256k1Sign.StepPacketJointX86_64
import ImportedProofs.Secp256k1Sign.StepChangeJointX86_64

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


structure CallPoint where
  buffers : OnDatagram.Buffers
  caller : Cpu

variable {a b : CallPoint} {c : Command} {size : Nat} {Q : Word → Prop}

def CallPoint.held (a : CallPoint) (P : Word → Prop) (n : Nat) := unread P a.caller n

structure Available (P : Word → Prop) (l : LinkLayout) (A : Crypto.Baseline.Authority) (base : Word) (a : CallPoint)
    (c : Command) (size n : Nat) : Prop where
  args : Entered l base a.buffers c size (invoke l base c a.caller)
  off : ∀ q, a.held P n q → ∀ k < 8, q ≠ a.caller.regs.rsp-8 + BitVec.ofNat 64 k
  handlers : HandlerAccess P l A base a.buffers a.caller c size n

def Responded (P : Word → Prop) (l : LinkLayout) (A : Crypto.Baseline.Authority) (base : Word) (a : CallPoint)
    (c : Command) (n : Nat) (t : Cpu) :=
  Handled l A base a.buffers a.caller c t ∧ HandlerFrame P base c a.caller t n

theorem Available.respond (h : Available P l A base a c size n) :
    ∃ t, Responded P l A base a c n t :=
  h.handlers.run h.off h.args

section Packet
open OnDatagram.X86_64

structure PacketInput (l : LinkLayout) (A : Crypto.Baseline.Authority) (base : Word) (a : CallPoint) (i : OnDatagram.Input)
    {p : Parameters} (h : Invocation p) : Prop where
  buffers : p.buffers = a.buffers
  input : h.input = i
  link : p.link = l
  authority : h.authority = A
  start : h.cpu = invoke l base (.datagram i) a.caller

def PacketPublic (P Q : Word → Prop) (l : LinkLayout) (A : Crypto.Baseline.Authority) (base : Word) (a b : CallPoint)
    (i : OnDatagram.Input) (n : Nat) :=
  ∃ p : Parameters, ∃ h k : Invocation p, PacketInput l A base a i h ∧ PacketInput l A base b i k ∧
    StepLoan h.ticket (a.held P n) ∧ StepLoan k.ticket (b.held Q n) ∧
    LoopPublic h.ticket k.ticket (a.held P n) (b.held Q n)

def PacketPair (l : LinkLayout) (A : Crypto.Baseline.Authority) (base : Word) (a b : CallPoint) (i : OnDatagram.Input) (s t : Cpu) :=
  ∃ p : Parameters, ∃ h k : Invocation p, PacketInput l A base a i h ∧ PacketInput l A base b i k ∧
    ∃ u v rest, Together h k u v rest ∧ Verified h u rest ∧ Verified k v rest ∧
      s = u.final ∧ t = v.final

variable {packet : OnDatagram.Input}

theorem PacketInput.returned {p : Parameters} {h : Invocation p} {u rest}
    (g : PacketInput l A base a packet h) (entry : Available P l A base a (.datagram packet) size n)
    (run : Verified h u rest)
    (keep : ∀ q, a.held P n q → u.final.mem.read q = h.cpu.mem.read q) :
    Responded P l A base a (.datagram packet) n u.final := by
  refine ⟨?_,?_⟩
  · show PacketRun l A base a.buffers a.caller packet u.final
    exact ⟨p,g.buffers,g.link,h,g.input,g.authority,g.start,u,rest,run,rfl⟩
  · obtain ⟨body,ret,_⟩ := run.abi
    refine resume_handler entry.args (body := body) ?_ entry.off ?_
    · rw [← g.start]; exact ret
    · rw [← g.start]; exact keep

theorem PacketPublic.pair (same : PacketPublic P Q l A base a b packet n)
    (one : Available P l A base a (.datagram packet) size n)
    (two : Available Q l A base b (.datagram packet) size n) :
    ∃ s t, Responded P l A base a (.datagram packet) n s ∧
      Responded Q l A base b (.datagram packet) n t ∧ PacketPair l A base a b packet s t := by
  obtain ⟨p,h,k,first,second,left,right,pub⟩ := same
  obtain ⟨u,v,rest,both,x,y,keep,keep'⟩ := h.loop_pair k pub left right
  exact ⟨_,_,first.returned one x keep,second.returned two y keep',
    p,h,k,first,second,u,v,rest,both,x,y,rfl,rfl⟩

end Packet

end Discv5.Step.X86_64
