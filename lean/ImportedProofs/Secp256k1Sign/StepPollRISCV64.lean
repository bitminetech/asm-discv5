import ImportedProofs.Secp256k1Sign.StepPacketResumeRISCV64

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

/-- Register and cursor invariant for the committed event loop. -/
structure LoopAt (l : LinkLayout) (base sp work : Word) (s : CPU)
    (b : Stream) (p n : Nat) (es : List Event) : Prop where
  pc : s.pc = base+444
  stack : s.reg 2 = sp
  scratch : s.reg 20 = work
  code : Installed l base s
  cursor : Cursor s.mem.read8 (s.reg 22) (s.reg 23) b p n es

def poll (s : CPU) := execute (loopCode.map ordinary) s

def Polled (l : LinkLayout) (base : Word) (s t : CPU) :=
  Run l base s (loopCode.map ordinary) t ∧
    (∃ block : List Site, block.length = (loopCode.map ordinary).length ∧ LogicalLocalPath l base s block t)

structure AfterPoll (l : LinkLayout) (base sp work : Word) (s : CPU)
    (b : Stream) (p n : Nat) (es : List Event) : Prop where
  pc : s.pc = base + (if es = [] then 516 else 448)
  stack : s.reg 2 = sp
  scratch : s.reg 20 = work
  code : Installed l base s
  cursor : Cursor s.mem.read8 (s.reg 22) (s.reg 23) b p n es

theorem LoopAt.test (h : LoopAt l base sp work s b p n es)
    (g : Ready (loopCode.map ordinary) s) :
    Polled l base s (poll s) ∧ AfterPoll l base sp work (poll s) b p n es := by
  obtain ⟨ran,code,tr,kept,cur,pc⟩ := loop_fetch h.pc h.cursor h.code g
  have len : (loopCode.map ordinary).length = loopCode.length := List.length_map _
  exact ⟨⟨ran,by rw [len];exact tr⟩,pc,kept.stack.trans h.stack,
    (kept.args 20 (by decide)).trans h.scratch,code,cur⟩

end Discv5.Step.RISCV64
