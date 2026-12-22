import ImportedProofs.Secp256k1Sign.StepPeerPairARM64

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

variable {a d : CallPoint} {c : Command} {size : Nat} {Q : Word → Prop}
  {buf : OnDatagram.Buffers}

def HandlerPublic (P Q : Word → Prop) (l : LinkLayout) (base : Word)
    (a d : CallPoint) (c : Command) (n : Nat) :=
  match c with
  | .datagram input => PacketPublic P Q l base a d input n
  | .lookup target => QueryPublic P Q l base a d target n
  | .addNode wire => PeerPublic P Q l base a d wire n
  | cmd => ChangePublic P Q l base a d cmd n

def HandlerPair (l : LinkLayout) (base : Word) (a d : CallPoint) (c : Command) (s t : State) :=
  match c with
  | .datagram input => PacketPair l base a d input s t
  | .lookup target => QueryPair l base a d target s t
  | .addNode wire => PeerPair l base a d wire s t
  | cmd => ChangePair l base a d cmd s t

theorem HandlerPublic.pair (h : HandlerPublic P Q l base a d c n)
    (one : Available P l base a c size n) (two : Available Q l base d c size n) :
    ∃ s t, Responded P l base a c n s ∧ Responded Q l base d c n t ∧
      HandlerPair l base a d c s t := by
  cases c with
  | datagram => exact PacketPublic.pair h one two
  | lookup => exact QueryPublic.pair h one two
  | addNode => exact PeerPublic.pair h one two
  | ipv4 | ipv6 | entry => exact ChangePublic.pair h rfl one two

def ReachedPoint (buf : OnDatagram.Buffers) (s : State) (a : CallPoint) :=
  a.buffers = buf ∧ a.caller = s

theorem CallAccess.point (g : CallAccess P l base buf s c size n)
    (text : Protects P l base)
    (pc : s.pc = base + BitVec.ofNat 64 (site (commandEdge c)))
    (code : (image l base).CodeLoaded s.mem) (live : s.status = .Running)
    (entry : Entered l base buf c size (invoke l base c s)) :
    ∃ a : CallPoint, ReachedPoint buf s a ∧ Available P l base a c size n ∧
      ∀ t, Responded P l base a c n t → Called l base buf s c t ∧ HandlerFrame P base c s t n ∧
      (image l base).CodeLoaded t.mem := by
  have jump := launch pc code live
  refine ⟨⟨buf,s⟩,⟨rfl,rfl⟩,⟨entry,g.1⟩,?_⟩
  rintro t ⟨run,frame⟩
  exact ⟨⟨jump,run⟩,frame,frame.loaded text code (g.2 t run)⟩

end Discv5.Step.ARM64
