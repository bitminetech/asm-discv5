import ImportedProofs.Discv5SendMessage.ARM64Protection

namespace Discv5.SendMessage.ARM64
open Arm64
open Discv5.Baseline
open PacketEncode (SameBytes)
open Discv5.Bucket.ARM64 (continuation)

set_option maxRecDepth 26000
set_option maxHeartbeats 1600000

variable {l : Layout} {i : Input} {s : State} {j : Nat} {code : Address → Prop}
open Discv5.Bucket.ARM64 (pushed stack Access)

open Crypto.Baseline (BorrowScope CallAccess DataRace borrow_accesses_race_free)

variable {c : Context l i code} {initial t : State}

/-- The caller supplies mappings, sizes and the scheduling environment for
    the entire invocation, including delegated cryptographic operations. -/
structure Interface (c : Context l i code) (initial : State) : Prop where
  call : Invocation c initial
  scratch : initial.mem.read64 l.scratch.base = BitVec.ofNat 64 l.scratch.bytes
  offset : initial.mem.read64 (l.actions.base+8) = 24
  rights : Rights l (callerCode initial).Contains (fun q => initial.mem.canRead q 1 = true)
    (fun q => initial.mem.canWrite q 1 = true) (fun q => initial.mem.canExec q 1 = true)
  schedule : ∃ outer : PacketEncode.ARM64.Peer (scope l code),
    c.peer = PacketEncode.ARM64.childPeer outer 0 (encoder_delegation call.origin.v code 0)

def Accessible (_c : Context l i code) (initial : State) (es : List Event) :=
  ∀ e, Wrapper es e → Fetches e (fun q => initial.mem.canExec q 1 = true) ∧
    Covers (fun q => initial.mem.canRead q 1 = true) e.read ∧
    Covers (fun q => initial.mem.canWrite q 1 = true) e.write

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
  exact borrow_accesses_race_free _ _ _ (encoder_access g inside) (peer.accesses (0+n) s trivial)

end Discv5.SendMessage.ARM64
