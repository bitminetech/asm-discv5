import ImportedProofs.Secp256k1Sign.StepPeerPairX86_64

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

variable {a d : CallPoint} {c : Command} {size : Nat} {Q : Word → Prop}
  {buf : OnDatagram.Buffers}

def HandlerPublic (P Q : Word → Prop) (l : LinkLayout) (A : Crypto.Baseline.Authority) (base : Word)
    (a d : CallPoint) (c : Command) (n : Nat) :=
  match c with
  | .datagram input => PacketPublic P Q l A base a d input n
  | .lookup target => QueryPublic P Q l base a d target n
  | .addNode wire => PeerPublic P Q l base a d wire n
  | cmd => ChangePublic P Q l base a d cmd n

def HandlerPair (l : LinkLayout) (A : Crypto.Baseline.Authority) (base : Word) (a d : CallPoint) (c : Command) (s t : Cpu) :=
  match c with
  | .datagram input => PacketPair l A base a d input s t
  | .lookup target => QueryPair l base a d target s t
  | .addNode wire => PeerPair l base a d wire s t
  | cmd => ChangePair l base a d cmd s t

theorem HandlerPublic.pair (h : HandlerPublic P Q l A base a d c n)
    (one : Available P l A base a c size n) (two : Available Q l A base d c size n) :
    ∃ s t, Responded P l A base a c n s ∧ Responded Q l A base d c n t ∧
      HandlerPair l A base a d c s t := by
  cases c with
  | datagram => exact PacketPublic.pair h one two
  | lookup => exact QueryPublic.pair h one two
  | addNode => exact PeerPublic.pair h one two
  | ipv4 | ipv6 | entry => exact ChangePublic.pair h rfl one two

def ReachedPoint (buf : OnDatagram.Buffers) (s : Cpu) (a : CallPoint) :=
  a.buffers = buf ∧ a.caller = s

theorem CallAccess.point (g : CallAccess P l A base buf s c size n)
    (text : RecordBuild.Change.covers P base (bytes l).length)
    (pc : s.rip = base + BitVec.ofNat 64 (site (commandEdge c)))
    (code : Installed l A.executable base s) (live : s.ms = none)
    (entry : Entered l base buf c size (invoke l base c s)) :
    ∃ a : CallPoint, ReachedPoint buf s a ∧ Available P l A base a c size n ∧
      ∀ t, Responded P l A base a c n t → Called l A base buf s c t ∧ HandlerFrame P base c s t n ∧
      Installed l A.executable base t := by
  obtain ⟨target,write,off,access⟩ := g
  obtain ⟨fetch,jump⟩ := launch pc code live target
  refine ⟨⟨buf,s⟩,⟨rfl,rfl⟩,⟨entry,off,access⟩,?_⟩
  rintro t ⟨run,frame⟩
  exact ⟨⟨fetch,jump,write,run⟩,frame,frame.loaded text code⟩

end Discv5.Step.X86_64
