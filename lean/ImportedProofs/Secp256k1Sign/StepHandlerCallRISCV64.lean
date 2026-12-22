import ImportedProofs.Secp256k1Sign.StepActiveRISCV64
import ImportedProofs.Secp256k1Sign.StepHandlerRISCV64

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

variable {buf : OnDatagram.Buffers} {size : Nat} {c : Command}

open LeanRV64D
open Discv5.Reseed.RISCV64
open Discv5.RISCV64.LinuxRAM (RAMFrame)

/-- Physical state and scheduled peer write at the handler branch. -/
structure BranchSite (s : CPU) where
  layout : TranslatedMemory
  ram : Word → Prop
  original : RegisterMachine
  initial : CPU
  current : RegisterMachine
  peer : Option (PeerWrite layout ram)
  platform : PeerPlatform layout ram original initial
  view : VirtualState layout current s
  system : SystemRegistersAgree original current
  permissions : SamePermission initial s
  frame : RAMFrame ram original current

def BranchSite.sent (h : BranchSite s) (l : LinkLayout) (base : Word)
    (c : Command) (m : RegisterMachine) : Prop :=
  PeerLocalPath h.layout h.ram h.current [h.peer] [(callSite l (commandEdge c)).instr] m ∧
    VirtualState h.layout m (invoke l base c s) ∧
    SystemRegistersAgree h.current m ∧ RAMFrame h.ram h.current m ∧
    NativeEffects (applyPeer h.current h.peer) m ∧
    (∀ a ∈ fetches l (commandEdge c) base, a.Within h.layout.observed)

def CallAccess (P : Word → Prop) (l : LinkLayout) (base : Word)
    (buf : OnDatagram.Buffers) (s : CPU) (c : Command) (size n : Nat) : Prop :=
  Sail.BitVec.access (base + relative l (commandEdge c)) 0 = 0#1 ∧
  ∃ h : BranchSite s, ∀ m, h.sent l base c m →
    HandlerAccess P l base buf s m c size n ∧
    (∀ t, Handled l base buf s m c t → Active l base t)

def Called (l : LinkLayout) (base : Word) (buf : OnDatagram.Buffers)
    (s : CPU) (c : Command) (t : CPU) : Prop :=
  ∃ h : BranchSite s, ∃ m, h.sent l base c m ∧ Handled l base buf s m c t

theorem CallAccess.run (g : CallAccess P l base buf s c size n)
    (text : RecordBuild.Change.covers P base (bytes l).length)
    (pc : s.pc = base + BitVec.ofNat 64 (site (commandEdge c)))
    (code : Installed l base s)
    (entry : Entered l base buf c size (invoke l base c s)) :
    ∃ t, Called l base buf s c t ∧ HandlerFrame P base c s t n ∧
      Installed l base t := by
  obtain ⟨aligned,h,grants⟩ := g
  obtain ⟨m,jump⟩ := launch pc code h.platform h.view h.system h.permissions h.frame aligned h.peer
  obtain ⟨access,exec⟩ := grants m jump
  obtain ⟨t,run,frame⟩ := access.run entry
  exact ⟨t,⟨h,m,jump,run⟩,frame,frame.loaded text code (exec t run)⟩

end Discv5.Step.RISCV64
