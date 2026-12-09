import Models.Discv5ShellClockX86_64LinuxBoundary

namespace Discv5.ShellClock.X86_64.Linux
open X86 Discv5.Baseline
open Discv5.ShellNow.X86_64.Linux (Grants ClockCompletion)

def expectedRandom (s : Cpu) (r : RandomCompletion) : RandomCall :=
  ⟨318, output s + 8#64, 32, 0,
    r.reply.bytes.zipIdx.map (fun (_, i) => output s + 8#64 + BitVec.ofNat 64 i)⟩

def Ambient (s t : Cpu) : Prop :=
  t.flags.df = s.flags.df ∧ t.fsBase = s.fsBase ∧ t.gsBase = s.gsBase ∧
  t.xmm = s.xmm ∧ t.mxcsr = s.mxcsr ∧ t.mmx = s.mmx

def Peer (s : Cpu) (a : Val) : Prop :=
  ¬(text s.rip).Contains a ∧ ¬(childText s.rip).Contains a ∧
  ¬(frame s.regs.rsp).Contains a ∧ ¬(tick s).Contains a ∧ ¬(returnSlot s.regs.rsp).Contains a

def patch (s : Cpu) (a : Val) (b : BitVec 8) : Cpu := {s with mem := s.mem.write a b}

structure PublicEq (s u : Cpu) (c d : ClockCompletion) (r q : RandomCompletion) : Prop where
  pc : s.rip = u.rip
  stack : s.regs.rsp = u.regs.rsp
  destination : output s = output u
  clock : c = d
  length : r.reply.bytes.length = q.reply.bytes.length
  success : r.reply.full ↔ q.reply.full

def Granted (g : Grants) (s : Cpu) (e : Observation) : Prop :=
  (∀ i < e.width, let a := e.pc + BitVec.ofNat 64 i
    (text s.rip).Contains a ∧ g.executable a ∧ canonical a = true) ∧
  (∀ a n, e.read = some (a,n) → ∀ i < n, let b := a + BitVec.ofNat 64 i
    ((frame s.regs.rsp).Contains b ∨ (returnSlot s.regs.rsp).Contains b) ∧ g.readable b ∧ canonical b = true) ∧
  (∀ a n, e.write = some (a,n) → ∀ i < n, let b := a + BitVec.ofNat 64 i
    ((frame s.regs.rsp).Contains b ∨ (tick s).Contains b) ∧ g.writable b ∧ canonical b = true) ∧
  (∀ call, e.random = some call → ∀ a ∈ call.touched,
    (entropy s).Contains a ∧ g.writable a ∧ canonical a = true)

def Result (s t : Cpu) (clock : Discv5.ShellNow.Reply) (r : RandomCompletion) : Prop :=
  match Discv5.ShellClock.RISCV64.Linux.reference clock r.reply with
  | .error status => t.regs.rax = status
  | .ok tick => t.regs.rax = 0#64 ∧ t.mem.readSize .q (output s) = tick.now ∧
      ∀ i < tick.entropy.length, t.mem.read (output s + 8#64 + BitVec.ofNat 64 i) = tick.entropy[i]!.toBitVec

def modeledCost (cost : Observation → Nat)
    (childCost : Discv5.ShellNow.X86_64.Linux.Observation → Nat) (mul div : Val → Val → Nat)
    (clock : ClockCompletion) (trace : Transcript) : Nat :=
  (((trace.before ++ trace.after).filter (fun e => e.random.isNone)).map cost).sum +
    Discv5.ShellNow.X86_64.Linux.modeledCost childCost mul div clock trace.clock

end Discv5.ShellClock.X86_64.Linux
