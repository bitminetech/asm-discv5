import ImportedProofs.Secp256k1Sign.StepTailCallRISCV64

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

variable {wake : Bool}

open LeanRV64D
open Discv5.Reseed.RISCV64
open Discv5.RISCV64.LinuxRAM (RAMFrame)


structure TailJump (l : LinkLayout) (base : Word) (wake : Bool) (s : CPU)
    (h : BranchSite (placed s)) (m : RegisterMachine) : Prop where
  setup : Moved l base s
  entry : TailArgument l base wake s (tailEntry l base wake s)
  call : PeerLocalPath h.layout h.ram h.current [h.peer] [(callSite l (tailEdge wake)).instr] m
  view : VirtualState h.layout m (tailEntry l base wake s)
  system : SystemRegistersAgree h.current m
  frame : RAMFrame h.ram h.current m
  effects : NativeEffects (applyPeer h.current h.peer) m
  reads : ∀ a ∈ fetches l (tailEdge wake) base, a.Within h.layout.observed

theorem tail_jump (pc : s.pc = base + BitVec.ofNat 64 (beforeTail wake))
    (code : Installed l base s)
    (h : BranchSite (placed s))
    (aligned : Sail.BitVec.access (base + relative l (tailEdge wake)) 0 = 0#1) :
    ∃ m, TailJump l base wake s h m := by
  obtain ⟨move,loaded⟩ := placed_run wake pc code
  have entry := tail_argument l pc
  have ip := placed_site pc
  have atCall : (placed s).pc = base + BitVec.ofNat 64 (callSite l (tailEdge wake)).offset := by
    rw [location];exact ip
  obtain ⟨even,exec,bits⟩ := loaded.call (tailEdge wake) atCall
  obtain ⟨m,run,view,sys,ram,eff,reads⟩ := scheduled l (tailEdge wake) base
    h.platform atCall bits h.view h.system h.permissions h.frame exec even aligned h.peer
  exact ⟨m,move,entry,run,view,sys,ram,eff,reads⟩

end Discv5.Step.RISCV64
