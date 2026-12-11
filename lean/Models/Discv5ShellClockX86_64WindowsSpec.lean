import Models.Discv5ShellClockX86_64WindowsBoundary

namespace Discv5.ShellClock.X86_64.Windows
open X86 Discv5.Baseline
open Discv5.ShellNow.X86_64.Windows (Grants Completion)

def expectedRandom (s : Cpu) (r : RandomCompletion) : RandomEvent :=
  ⟨0, output s + 8, 32, 2,
    r.bytes.zipIdx.map (fun (_, i) => output s + 8 + BitVec.ofNat 64 i),
    r.homeWrites.map (fun (i, _) => s.regs.rsp - 88 + BitVec.ofNat 64 i.val)⟩

def Saved (s t : Cpu) : Prop :=
  (∀ r : GPR, r ∉ [.rax, .rcx, .rdx, .r8, .r9, .r10, .r11, .rsp] → t.regs.get r = s.regs.get r) ∧
  (∀ r : XmmReg, r ∈ [.x6,.x7,.x8,.x9,.x10,.x11,.x12,.x13,.x14,.x15] → t.xmm.get r = s.xmm.get r)

def Ambient (s t : Cpu) : Prop :=
  t.flags.df = s.flags.df ∧ t.fsBase = s.fsBase ∧ t.gsBase = s.gsBase ∧
  (t.mxcsr &&& 0xffffffc0#32) = (s.mxcsr &&& 0xffffffc0#32)

def Peer (s : Cpu) (a : Val) : Prop :=
  ¬(text s.rip).Contains a ∧ ¬(childText s.rip).Contains a ∧
  ¬(rngThunk s.rip).Contains a ∧ ¬(rngSlot s.rip).Contains a ∧
  ¬(clockThunk s.rip).Contains a ∧ ¬(clockSlot s.rip).Contains a ∧
  ¬(frame s.regs.rsp).Contains a ∧ ¬(childFrame s.regs.rsp).Contains a ∧
  ¬(tick s).Contains a ∧ ¬(returnSlot s.regs.rsp).Contains a

def patch (s : Cpu) (a : Val) (b : BitVec 8) : Cpu := {s with mem := s.mem.write a b}

structure PublicEq (clockAPI rngAPI otherClock otherRNG : Val)
    (s u : Cpu) (c d : Completion) (r q : RandomCompletion) : Prop where
  pc : s.rip = u.rip
  stack : s.regs.rsp = u.regs.rsp
  destination : output s = output u
  link : continuation s = continuation u
  clockAPI : clockAPI = otherClock
  rngAPI : rngAPI = otherRNG
  clock : c.value = d.value
  clockHome : c.homeWrites.map Prod.fst = d.homeWrites.map Prod.fst
  length : r.bytes.length = q.bytes.length
  rngHome : r.homeWrites.map Prod.fst = q.homeWrites.map Prod.fst
  success : r.status = 0 ↔ q.status = 0

def entropy (s : Cpu) : Region := ⟨output s + 8, 32⟩
def home (s : Cpu) : Region := ⟨s.regs.rsp - 88, 32⟩

def Granted (g : Grants) (api : Val) (s : Cpu) (e : Observation) : Prop :=
  (e.random.isSome → e.pc = api) ∧
  (e.random.isNone → ∀ i < e.width, let a := e.pc + BitVec.ofNat 64 i
    ((text s.rip).Contains a ∨ (rngThunk s.rip).Contains a) ∧ g.executable a ∧ canonical a = true) ∧
  (∀ a n, e.read = some (a,n) → ∀ i < n, let b := a + BitVec.ofNat 64 i
    ((frame s.regs.rsp).Contains b ∨ (returnSlot s.regs.rsp).Contains b ∨ (rngSlot s.rip).Contains b) ∧
      g.readable b ∧ canonical b = true) ∧
  (∀ a n, e.write = some (a,n) → ∀ i < n, let b := a + BitVec.ofNat 64 i
    ((frame s.regs.rsp).Contains b ∨ (tick s).Contains b) ∧ g.writable b ∧ canonical b = true) ∧
  (∀ call, e.random = some call →
    (∀ a ∈ call.entropyWrites, (entropy s).Contains a ∧ g.writable a ∧ canonical a = true) ∧
    (∀ a ∈ call.homeWrites, (home s).Contains a ∧ g.writable a ∧ canonical a = true))

def Result (s t : Cpu) (clock : Completion) (r : RandomCompletion) : Prop :=
  t.regs.rax = (if r.status = 0 then 0 else 8) ∧ t.mem.readSize .q (output s) = clock.value / 10000 ∧
  (∀ i < r.bytes.length, t.mem.read (output s + 8 + BitVec.ofNat 64 i) = r.bytes[i]!.toBitVec) ∧
  (∀ i, r.bytes.length ≤ i → i < 32 → t.mem.read (output s + 8 + BitVec.ofNat 64 i) =
    s.mem.read (output s + 8 + BitVec.ofNat 64 i))

def modeledCost (cost : Observation → Nat)
    (clockCost : Discv5.ShellNow.X86_64.Windows.Observation → Nat) (trace : Transcript) : Nat :=
  (((trace.before ++ trace.after).filter (fun e => e.random.isNone)).map cost).sum +
    ((trace.clock.filter (fun e => !e.call)).map clockCost).sum

end Discv5.ShellClock.X86_64.Windows
