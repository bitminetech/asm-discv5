import ImportedProofs.Secp256k1Sign.StepActiveARM64
import ImportedProofs.Secp256k1Sign.StepHandlerARM64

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

variable {buf : OnDatagram.Buffers} {size : Nat} {c : Command}

def CallAccess (P : Word → Prop) (l : LinkLayout) (base : Word)
    (buf : OnDatagram.Buffers) (s : State) (c : Command) (size n : Nat) : Prop :=
  HandlerAccess P l base buf s c size n ∧
  (∀ t, Handled l base buf s c t → Active l base s t)

def Called (l : LinkLayout) (base : Word) (buf : OnDatagram.Buffers)
    (s : State) (c : Command) (t : State) : Prop :=
  Run l base s (decodedEvents [branch l (commandEdge c)] s) (invoke l base c s) ∧
  Handled l base buf s c t

theorem CallAccess.run (g : CallAccess P l base buf s c size n)
    (text : Protects P l base)
    (pc : s.pc = base + BitVec.ofNat 64 (site (commandEdge c)))
    (code : (image l base).CodeLoaded s.mem) (live : s.status = .Running)
    (entry : Entered l base buf c size (invoke l base c s)) :
    ∃ t, Called l base buf s c t ∧ HandlerFrame P base c s t n ∧
      (image l base).CodeLoaded t.mem := by
  have jump := launch pc code live
  obtain ⟨t,run,frame⟩ := g.1.run entry
  exact ⟨t,⟨jump,run⟩,frame,frame.loaded text code (g.2 t run)⟩

end Discv5.Step.ARM64
