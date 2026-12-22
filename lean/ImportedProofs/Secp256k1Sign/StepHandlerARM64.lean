import ImportedProofs.Secp256k1Sign.StepPacketServiceARM64
import ImportedProofs.Secp256k1Sign.StepPeerServiceARM64
import ImportedProofs.Secp256k1Sign.StepQueryServiceARM64
import ImportedProofs.Secp256k1Sign.StepChangeServiceARM64

namespace Discv5.Step.ARM64

open Arm64 Crypto.ARM64.Imported
open Zero.ARM64 (Within)

set_option maxRecDepth 50000
set_option maxHeartbeats 6200000

variable {l : LinkLayout} {base : Word} {s t : State}

variable {i : Input} {es : List Event} {P : Word → Prop}

variable {buf : OnDatagram.Buffers} {size n : Nat}

variable {c : Command}

def HandlerAccess (P : Word → Prop) (l : LinkLayout) (base : Word) (buf : OnDatagram.Buffers) (s : State)
    (c : Command) (size n : Nat) : Prop :=
  match c with
  | .datagram v => PacketAccess P l base buf s v size n
  | .addNode v => PeerAccess P l base buf s v size n
  | .lookup v => QueryAccess P l base buf s v n
  | c => ChangeAccess P l base buf s c size n

/-- Child executions retain their own reference result, entry state and final machine. -/
def Handled (l : LinkLayout) (base : Word) (buf : OnDatagram.Buffers) (s : State)
    (c : Command) (t : State) : Prop :=
  match c with
  | .datagram v => PacketRun l base buf s v t
  | .addNode v => PeerRun l base buf s v t
  | .lookup v => QueryRun l base buf s v t
  | c => ChangeRun l base buf s c t

theorem HandlerAccess.run (g : HandlerAccess P l base buf s c size n)
    (entered : Entered l base buf c size (invoke l base c s)) :
    ∃ t, Handled l base buf s c t ∧ HandlerFrame P base c s t n := by
  cases c with
  | datagram _ => exact PacketAccess.run g entered
  | addNode _ => exact PeerAccess.run g entered
  | lookup _ => exact QueryAccess.run g entered
  | ipv4 | ipv6 | entry => exact ChangeAccess.run g rfl entered

end Discv5.Step.ARM64
