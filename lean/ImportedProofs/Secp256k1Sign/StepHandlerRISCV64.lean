import ImportedProofs.Secp256k1Sign.StepPacketServiceRISCV64
import ImportedProofs.Secp256k1Sign.StepPeerServiceRISCV64
import ImportedProofs.Secp256k1Sign.StepQueryServiceRISCV64
import ImportedProofs.Secp256k1Sign.StepChangeServiceRISCV64

namespace Discv5.Step.RISCV64

open Crypto.RISCV64 Crypto.RISCV64.SailPort
open Zero.ARM64 (Within)
open Discv5.RecordBuild.RISCV64 (ordinary)

set_option maxRecDepth 50000
set_option maxHeartbeats 6200000

variable {l : LinkLayout} {base : Word} {s t : CPU}

variable {i : Input} {es : List Event} {P : Word → Prop}

open LeanRV64D
open Discv5.Reseed.RISCV64 (TranslatedMemory VirtualState)
open Discv5.RecordChange.RISCV64 (projection)


variable {buf : OnDatagram.Buffers} {size n : Nat} {m : RegisterMachine}

variable {c : Command}

def HandlerAccess (P : Word → Prop) (l : LinkLayout) (base : Word) (buf : OnDatagram.Buffers) (s : CPU) (m : RegisterMachine)
    (c : Command) (size n : Nat) : Prop :=
  match c with
  | .datagram v => PacketAccess P l base buf s m v size n
  | .addNode v => PeerAccess P l base buf s m v size n
  | .lookup v => QueryAccess P l base buf s m v n
  | c => ChangeAccess P l base buf s m c size n

/-- Child executions retain their own reference result, entry state and final machine. -/
def Handled (l : LinkLayout) (base : Word) (buf : OnDatagram.Buffers) (s : CPU) (m : RegisterMachine)
    (c : Command) (t : CPU) : Prop :=
  match c with
  | .datagram v => PacketRun l base buf s m v t
  | .addNode v => PeerRun l base buf s m v t
  | .lookup v => QueryRun l base buf s m v t
  | c => ChangeRun l base buf s m c t

theorem HandlerAccess.run (g : HandlerAccess P l base buf s m c size n)
    (entered : Entered l base buf c size (invoke l base c s)) :
    ∃ t, Handled l base buf s m c t ∧ HandlerFrame P base c s t n := by
  cases c with
  | datagram _ => exact PacketAccess.run g entered
  | addNode _ => exact PeerAccess.run g entered
  | lookup _ => exact QueryAccess.run g entered
  | ipv4 | ipv6 | entry => exact ChangeAccess.run g rfl entered

end Discv5.Step.RISCV64
