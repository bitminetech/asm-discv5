import ImportedProofs.Discv5SendMessage.X86_64Protection

namespace Discv5.SendMessage.X86_64
open X86
open Crypto.X86_64 (byteView byteView_read64)
open Discv5.Baseline
open PacketEncode (SameBytes)
open Discv5.NodeAdd.X86_64 (continuation)

set_option maxRecDepth 26000
set_option maxHeartbeats 1600000

variable {l : Layout} {i : Input} {s : Cpu} {j : Nat} {code : Address → Prop}
open Discv5.NodeAdd.X86_64 (Access)

open Crypto.Baseline (BorrowScope CallAccess DataRace borrow_accesses_race_free)

variable {c : Context l i code} {initial t : Cpu}

/-- The caller supplies mappings, sizes and the scheduling environment for
    the entire invocation, including delegated cryptographic operations. -/
structure Interface (c : Context l i code) (initial : Cpu) : Prop where
  call : Invocation c initial
  scratch : (byteView initial.mem).read64 l.scratch.base = BitVec.ofNat 64 l.scratch.bytes
  offset : (byteView initial.mem).read64 (l.actions.base+8) = 24
  rights : Rights l (callerCode initial).Contains c.bind.auth.readable c.bind.auth.writable c.bind.auth.executable
  canonical : ∀ a, (scope l code).protected a → X86.canonical a = true
  schedule : ∃ outer : PacketEncode.X86_64.Peer (scope l code),
    c.peer = PacketEncode.X86_64.childPeer outer 0 (encoder_delegation call.origin.v code 0)

def Accessible (c : Context l i code) (_initial : Cpu) (es : List Event) :=
  ∀ e, Wrapper es e → Fetches e c.bind.auth.executable ∧
    Covers c.bind.auth.readable e.read ∧
    Covers c.bind.auth.writable e.write

theorem accessible {es} (g : Interface c initial) (run : Execution c initial es t) :
    Accessible c initial es :=
  wrapper_permissions g.call run g.rights

theorem encoder_access (g : Interface c initial) {e}
    (inside : CallAccess (PacketEncode.packetScope (l.encoder (selected i) 0) l.frame (encoderLoan l code)) e) :
    CallAccess (scope l code) e :=
  (encoder_delegation g.call.origin.v code 0).access inside

theorem no_race (g : Interface c initial) {e}
    (inside : CallAccess (PacketEncode.packetScope (l.encoder (selected i) 0) l.frame (encoderLoan l code)) e) :
    ∀ n s, ¬DataRace e (c.peer.event n s) := by
  obtain ⟨peer,h⟩ := g.schedule
  intro n s
  rw [h]
  exact borrow_accesses_race_free _ _ _ (encoder_access g inside) (peer.permitted (0+n) s)

end Discv5.SendMessage.X86_64
