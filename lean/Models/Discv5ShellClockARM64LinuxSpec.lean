import Models.Discv5ShellClockARM64LinuxBoundary
import Proofs.Discv5ShellNowARM64LinuxReplay

namespace Discv5.ShellClock.ARM64.Linux

open Arm64 Discv5.Baseline
open Discv5.ShellClock.RISCV64.Linux (RandomReply)

def Result (s t : State) (clock : Discv5.ShellNow.Reply) (random : RandomReply) : Prop :=
  match Discv5.ShellClock.RISCV64.Linux.reference clock random with
  | .error status => t.readReg64 .x0 = status
  | .ok tick => t.readReg64 .x0 = 0#64 ∧ t.mem.read64 (destination s) = tick.now ∧
      ∀ i < tick.entropy.length, t.mem.read8 (destination s + 8#64 + BitVec.ofNat 64 i) = tick.entropy[i]!.toBitVec

structure PublicEq (s u : State) (clock other : Discv5.ShellNow.ARM64.Linux.Completion)
    (random more : RandomReply) : Prop where
  pc : s.pc = u.pc
  stack : s.sp = u.sp
  destination : destination s = destination u
  clock : clock = other
  length : random.bytes.length = more.bytes.length
  success : random.full ↔ more.full

def modeledCost (cost : Observation → Nat) (childCost : Discv5.ShellNow.ARM64.Linux.Observation → Nat)
    (mul div : Address → Address → Nat) (clock : Discv5.ShellNow.ARM64.Linux.Completion)
    (trace : Transcript) : Nat :=
  ((trace.before ++ trace.after).filter (fun e => e.random.isNone)).map cost |>.sum |>.add
    (Discv5.ShellNow.ARM64.Linux.publicCost childCost mul div clock trace.clock)

def Borrowed (s : State) (a : Address) : Prop :=
  (frame s).Contains a ∨ (childFrame s).Contains a ∨ (tick s).Contains a

def FramePreserved (s t : State) : Prop :=
  ∀ a, ¬Borrowed s a → t.mem.cells a = s.mem.cells a

def ExtraSaved (s t : State) : Prop :=
  ∀ r : BitVec 5, r = 25 ∨ r = 26 ∨ r = 27 ∨ r = 28 → t.regs.read r = s.regs.read r

def expectedRandom (s : State) (reply : RandomReply) : RandomEvent :=
  ⟨278, destination s + 8#64, 32, 0,
    reply.bytes.zipIdx.map (fun (_, n) => destination s + 8#64 + BitVec.ofNat 64 n)⟩

def Peer (s : State) (a : Address) : Prop :=
  ¬ (code s).Contains a ∧ ¬ (childCode s).Contains a ∧ ¬ Borrowed s a

def patch (s : State) (a : Address) (b : BitVec 8) : State := s.setMem (s.mem.write8 a b)

def ambient (s : State) : State :=
  {s with pc := 0, sp := 0, regs := RegFile.empty, mem := Memory.empty, pstate := PState.zero}

def AccessGranted (s : State) (e : Observation) : Prop :=
  s.mem.canExec e.pc 4 = true ∧
  (∀ a width, e.read = some (a, width) → s.mem.canRead a width = true) ∧
  (∀ a width, e.write = some (a, width) → s.mem.canWrite a width = true)

end Discv5.ShellClock.ARM64.Linux
