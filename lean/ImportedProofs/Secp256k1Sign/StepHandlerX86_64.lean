import ImportedProofs.Secp256k1Sign.StepPacketServiceX86_64
import ImportedProofs.Secp256k1Sign.StepPeerServiceX86_64
import ImportedProofs.Secp256k1Sign.StepQueryServiceX86_64
import ImportedProofs.Secp256k1Sign.StepChangeServiceX86_64

namespace Discv5.Step.X86_64

open X86
open Zero.ARM64 (Within)
open Crypto.X86_64 (byteView byteView_read byteView_read64)

set_option maxRecDepth 50000
set_option maxHeartbeats 6200000

variable {l : LinkLayout} {base : Word} {s t : Cpu}

variable {i : Input} {es : List Event} {P : Word → Prop}



variable {buf : OnDatagram.Buffers} {size n : Nat} {A : Crypto.Baseline.Authority}

variable {c : Command}

def HandlerAccess (P : Word → Prop) (l : LinkLayout) (A : Crypto.Baseline.Authority) (base : Word) (buf : OnDatagram.Buffers) (s : Cpu)
    (c : Command) (size n : Nat) : Prop :=
  match c with
  | .datagram v => PacketAccess P l A base buf s v size n
  | .addNode v => PeerAccess P l base buf s v size n
  | .lookup v => QueryAccess P l base buf s v n
  | c => ChangeAccess P l base buf s c size n

/-- Child executions retain their own reference result, entry state and final machine. -/
def Handled (l : LinkLayout) (A : Crypto.Baseline.Authority) (base : Word) (buf : OnDatagram.Buffers) (s : Cpu)
    (c : Command) (t : Cpu) : Prop :=
  match c with
  | .datagram v => PacketRun l A base buf s v t
  | .addNode v => PeerRun l base buf s v t
  | .lookup v => QueryRun l base buf s v t
  | c => ChangeRun l base buf s c t

theorem HandlerAccess.run (g : HandlerAccess P l A base buf s c size n)
    (off : ∀ q, unread P s n q → ∀ k < 8, q ≠ s.regs.rsp-8 + BitVec.ofNat 64 k)
    (entered : Entered l base buf c size (invoke l base c s)) :
    ∃ t, Handled l A base buf s c t ∧ HandlerFrame P base c s t n := by
  cases c with
  | datagram _ => exact PacketAccess.run g off entered
  | addNode _ => exact PeerAccess.run g off entered
  | lookup _ => exact QueryAccess.run g off entered
  | ipv4 | ipv6 | entry => exact ChangeAccess.run g rfl off entered

end Discv5.Step.X86_64
