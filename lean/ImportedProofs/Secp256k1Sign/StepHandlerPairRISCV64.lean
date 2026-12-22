import ImportedProofs.Secp256k1Sign.StepPeerPairRISCV64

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

variable {a d : CallPoint} {c : Command} {size : Nat} {Q : Word → Prop}
  {buf : OnDatagram.Buffers}

def HandlerPublic (P Q : Word → Prop) (l : LinkLayout) (base : Word)
    (a d : CallPoint) (c : Command) (n : Nat) :=
  match c with
  | .datagram input => PacketPublic P Q l base a d input n
  | .lookup target => QueryPublic P Q l base a d target n
  | .addNode wire => PeerPublic P Q l base a d wire n
  | cmd => ChangePublic P Q l base a d cmd n

def HandlerPair (l : LinkLayout) (base : Word) (a d : CallPoint) (c : Command) (s t : CPU) :=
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

def ReachedPoint (l : LinkLayout) (base : Word) (buf : OnDatagram.Buffers) (s : CPU) (c : Command) (a : CallPoint) :=
  a.buffers = buf ∧ a.caller = s ∧ ∃ h : BranchSite s, h.sent l base c a.machine

theorem CallAccess.point (g : CallAccess P l base buf s c size n)
    (text : RecordBuild.Change.covers P base (bytes l).length)
    (pc : s.pc = base + BitVec.ofNat 64 (site (commandEdge c)))
    (code : Installed l base s)
    (entry : Entered l base buf c size (invoke l base c s)) :
    ∃ a : CallPoint, ReachedPoint l base buf s c a ∧ Available P l base a c size n ∧
      ∀ t, Responded P l base a c n t → Called l base buf s c t ∧ HandlerFrame P base c s t n ∧
      Installed l base t := by
  obtain ⟨aligned,h,grants⟩ := g
  obtain ⟨m,jump⟩ := launch pc code h.platform h.view h.system h.permissions h.frame aligned h.peer
  obtain ⟨access,exec⟩ := grants m jump
  refine ⟨⟨buf,s,m⟩,⟨rfl,rfl,h,jump⟩,⟨entry,access⟩,?_⟩
  rintro t ⟨run,frame⟩
  exact ⟨⟨h,m,jump,run⟩,frame,frame.loaded text code (exec t run)⟩

end Discv5.Step.RISCV64
