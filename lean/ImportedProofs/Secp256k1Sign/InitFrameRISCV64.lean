import ImportedProofs.Secp256k1Sign.InitArgsRISCV64

namespace Discv5.Init.RISCV64

open Discv5.Baseline (Address)
open Crypto.RISCV64

set_option maxRecDepth 30000
set_option maxHeartbeats 2500000

structure Frame where
  base : Address
  sp : Address
  config : Address
  output : Address

def frame (s : CPU) : Frame :=
  ⟨s.pc,s.reg 2 - 2272,s.reg 10,s.reg 11⟩

def Frame.stage (f : Frame) := f.sp + 176
def Frame.pool (f : Frame) := f.base - BitVec.ofNat 64 poolDistance
def Frame.target (f : Frame) (l : LinkLayout) (e : Edge) :=
  f.base + BitVec.ofInt 64 (targetOffset l e)
def Frame.back (f : Frame) (e : Edge) := f.base + BitVec.ofNat 64 (site e + 4)

structure Fixed (f : Frame) (s : CPU) : Prop where
  stack : s.reg 2 = f.sp
  config : s.reg 9 = f.config
  stage : s.reg 18 = f.stage
  output : s.reg 19 = f.output

structure At (f : Frame) (s : CPU) (off : Nat) : Prop extends Fixed f s where
  pc : s.pc = f.base + BitVec.ofNat 64 off

def invoke (l : LinkLayout) (f : Frame) (e : Edge) (s : CPU) : CPU :=
  entryState l e f.base s

variable {f : Frame} {s t : CPU} {n : Nat} {e : Edge} {l : LinkLayout}

theorem At.advance (h : At f s n) {size : Address} (ready : Ready s t size)
    (endAt : BitVec.ofNat 64 n + size = BitVec.ofNat 64 (site e)) : At f t (site e) := by
  refine ⟨⟨ready.stack.trans h.stack,
    ready.config.trans h.config,ready.stage.trans h.stage,ready.output.trans h.output⟩,?_⟩
  rw [ready.pc,h.pc,BitVec.add_assoc,endAt]

theorem opening_at (s : CPU) :
    let t := openedState s
    At (frame s) t (site .stage) ∧
    t.reg 10 = (frame s).stage ∧ t.reg 11 = 2096 := by
  have op := open_frame s
  have stage : (openedState s).reg 18 = (frame s).stage :=
    op.scratch.trans (congrArg (· + 176) op.stack)
  exact ⟨⟨⟨op.stack,op.config,stage,op.output⟩,op.pc⟩,
    op.dst.trans stage,op.len⟩

theorem At.link (h : At f s (site e)) :
    (invoke l f e s).reg 1 = f.back e := by
  simp (config := {decide := true}) [invoke,entryState,CPU.put,CPU.advance,CPU.reg,h.pc,
    BitVec.add_assoc,Frame.back,BitVec.ofNat_add]

end Discv5.Init.RISCV64
