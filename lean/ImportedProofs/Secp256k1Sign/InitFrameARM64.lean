import ImportedProofs.Secp256k1Sign.InitArgsARM64

namespace Discv5.Init.ARM64

open Discv5.Baseline (Address)
open Arm64 Crypto.ARM64.Imported

set_option maxRecDepth 30000
set_option maxHeartbeats 2500000

structure Frame where
  base : Address
  sp : Address
  config : Address
  output : Address

def frame (s : State) : Frame :=
  ⟨s.pc,s.sp - 2256,s.readReg64 .x0,s.readReg64 .x1⟩

def Frame.stage (f : Frame) := f.sp + 64
def Frame.pool (f : Frame) := f.base - BitVec.ofNat 64 poolDistance
def Frame.target (f : Frame) (l : LinkLayout) (e : Edge) :=
  f.base + BitVec.ofInt 64 (targetOffset l e)
def Frame.back (f : Frame) (e : Edge) := f.base + BitVec.ofNat 64 (site e + 4)

structure Fixed (f : Frame) (s : State) : Prop where
  live : s.status = .Running
  stack : s.sp = f.sp
  config : s.readReg64 .x19 = f.config
  stage : s.readReg64 .x20 = f.stage
  output : s.readReg64 .x21 = f.output

structure At (f : Frame) (s : State) (off : Nat) : Prop extends Fixed f s where
  pc : s.pc = f.base + BitVec.ofNat 64 off

def invoke (l : LinkLayout) (f : Frame) (e : Edge) (s : State) : State :=
  (s.writeReg64 .lr (s.pc + 4)).setPC (f.target l e)

variable {f : Frame} {s t : State} {n : Nat} {e : Edge} {l : LinkLayout}

theorem At.advance (h : At f s n) {size : Address} (ready : Ready s t size)
    (endAt : BitVec.ofNat 64 n + size = BitVec.ofNat 64 (site e)) : At f t (site e) := by
  refine ⟨⟨ready.live.trans h.live,ready.stack.trans h.stack,
    ready.config.trans h.config,ready.stage.trans h.stage,ready.output.trans h.output⟩,?_⟩
  rw [ready.pc,h.pc,BitVec.add_assoc,endAt]

theorem opening_at (s : State) (live : s.status = .Running)
    (access : Discv5.Imported.Secp256k1LiftX.ARM64.SaveAccess s) :
    let t := runDecoded prepare s
    At (frame s) t (site .stage) ∧
    t.readReg64 .x0 = (frame s).stage ∧ t.readReg64 .x1 = 2096 := by
  have op := open_frame s access
  have stage : (runDecoded prepare s).readReg64 .x20 = (frame s).stage :=
    op.scratch.trans (congrArg (· + 64) op.stack)
  exact ⟨⟨⟨op.live.trans live,op.stack,op.config,stage,op.output⟩,op.pc⟩,
    op.dst.trans stage,op.len⟩

theorem At.branch (h : At f s (site e)) :
    runDecoded [branch l e] s = invoke l f e s := call_effect l e f.base s h.pc

theorem At.link (h : At f s (site e)) :
    (invoke l f e s).readReg64 .lr = f.back e := by
  change s.pc + 4 = _
  rw [h.pc,BitVec.add_assoc,Frame.back,BitVec.ofNat_add]; rfl

end Discv5.Init.ARM64
