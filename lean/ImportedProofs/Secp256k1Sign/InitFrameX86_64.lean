import ImportedProofs.Secp256k1Sign.InitArgsX86_64

namespace Discv5.Init.X86_64

open Discv5.Baseline (Address)
open X86
open Crypto.ChaCha20.X86_64 (execute)

set_option maxRecDepth 30000
set_option maxHeartbeats 2500000

structure Frame where
  base : Address
  sp : Address
  config : Address
  output : Address

def frame (s : Cpu) : Frame :=
  ⟨s.rip,s.regs.get .rsp - 2216,s.regs.get .rdi,s.regs.get .rsi⟩

def Frame.stage (f : Frame) := f.sp + 64
def Frame.pool (f : Frame) := f.base - BitVec.ofNat 64 poolDistance
def Frame.target (f : Frame) (l : LinkLayout) (e : Edge) :=
  f.base + BitVec.ofInt 64 (targetOffset l e)
def Frame.back (f : Frame) (e : Edge) := f.base + BitVec.ofNat 64 (site e + 5)

structure Fixed (f : Frame) (s : Cpu) : Prop where
  live : s.ms = none
  direction : s.flags.df = false
  stack : s.regs.get .rsp = f.sp
  config : s.regs.get .rbx = f.config
  stage : s.regs.get .rbp = f.stage
  output : s.regs.get .r12 = f.output

structure At (f : Frame) (s : Cpu) (off : Nat) : Prop extends Fixed f s where
  pc : s.rip = f.base + BitVec.ofNat 64 off

def invoke (l : LinkLayout) (f : Frame) (e : Edge) (s : Cpu) : Cpu :=
  enter l e f.base s

variable {f : Frame} {s t : Cpu} {n : Nat} {e : Edge} {l : LinkLayout}

theorem At.advance (h : At f s n) {size : Address} (ready : Ready s t size)
    (endAt : BitVec.ofNat 64 n + size = BitVec.ofNat 64 (site e)) : At f t (site e) := by
  refine ⟨⟨ready.live,ready.direction.trans h.direction,ready.stack.trans h.stack,
    ready.config.trans h.config,ready.stage.trans h.stage,ready.output.trans h.output⟩,?_⟩
  rw [ready.pc,h.pc,BitVec.add_assoc,endAt]

theorem opening_at (s : Cpu) (live : s.ms = none) (df : s.flags.df = false) :
    let t := execute prepare s
    At (frame s) t (site .stage) ∧
    t.regs.get .rdi = (frame s).stage ∧ t.regs.get .rsi = 2096 := by
  have op := open_frame s live
  have stage : (execute prepare s).regs.get .rbp = (frame s).stage :=
    op.scratch.trans (congrArg (· + 64) op.stack)
  exact ⟨⟨⟨op.live,op.direction.trans df,op.stack,op.config,stage,op.output⟩,op.pc⟩,
    op.dst.trans stage,op.len⟩

theorem At.branch (h : At f s (site e)) (ok : canonical (f.target l e) = true) :
    step (branch l e) s = invoke l f e s := call_effect l e f.base s h.live h.pc ok

end Discv5.Init.X86_64
