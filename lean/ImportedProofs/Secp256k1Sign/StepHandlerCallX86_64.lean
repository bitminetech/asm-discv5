import ImportedProofs.Secp256k1Sign.StepActiveX86_64
import ImportedProofs.Secp256k1Sign.StepHandlerX86_64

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

variable {buf : OnDatagram.Buffers} {size : Nat} {c : Command}

def CallAccess (P : Word → Prop) (l : LinkLayout) (A : Crypto.Baseline.Authority) (base : Word)
    (buf : OnDatagram.Buffers) (s : Cpu) (c : Command) (size n : Nat) : Prop :=
  canonical (base + BitVec.ofInt 64 (targetOffset l (commandEdge c))) = true ∧
  (∀ k < 8, let a := s.regs.rsp-8 + BitVec.ofNat 64 k
    canonical a = true ∧ A.writable a) ∧
  (∀ q, unread P s n q → ∀ k < 8, q ≠ s.regs.rsp-8 + BitVec.ofNat 64 k) ∧
  HandlerAccess P l A base buf s c size n

def Called (l : LinkLayout) (A : Crypto.Baseline.Authority) (base : Word) (buf : OnDatagram.Buffers)
    (s : Cpu) (c : Command) (t : Cpu) : Prop :=
  Fetched A.executable s (branch l (commandEdge c)) ∧
  step (branch l (commandEdge c)) s = invoke l base c s ∧
  (∀ k < 8, let a := s.regs.rsp-8 + BitVec.ofNat 64 k
    canonical a = true ∧ A.writable a) ∧
  Handled l A base buf s c t

theorem CallAccess.run (g : CallAccess P l A base buf s c size n)
    (text : RecordBuild.Change.covers P base (bytes l).length)
    (pc : s.rip = base + BitVec.ofNat 64 (site (commandEdge c)))
    (code : Installed l A.executable base s) (live : s.ms = none)
    (entry : Entered l base buf c size (invoke l base c s)) :
    ∃ t, Called l A base buf s c t ∧ HandlerFrame P base c s t n ∧
      Installed l A.executable base t := by
  obtain ⟨target,write,off,access⟩ := g
  obtain ⟨fetch,jump⟩ := launch pc code live target
  obtain ⟨t,run,frame⟩ := access.run off entry
  exact ⟨t,⟨fetch,jump,write,run⟩,frame,frame.loaded text code⟩

end Discv5.Step.X86_64
