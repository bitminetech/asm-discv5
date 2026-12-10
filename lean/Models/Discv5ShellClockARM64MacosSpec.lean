import Models.Discv5ShellClockARM64MacosBoundary

namespace Discv5.ShellClock.ARM64.Macos
open Arm64 Discv5.Baseline

def Restored (s t : State) : Prop :=
  t.readReg64 (.gpr 19) = s.readReg64 (.gpr 19) ∧ t.readReg64 (.gpr 20) = s.readReg64 (.gpr 20) ∧
  t.readReg64 (.gpr 21) = s.readReg64 (.gpr 21) ∧ t.readReg64 (.gpr 22) = s.readReg64 (.gpr 22) ∧
  t.readReg64 (.gpr 23) = s.readReg64 (.gpr 23) ∧ t.readReg64 (.gpr 24) = s.readReg64 (.gpr 24) ∧
  t.readReg64 (.gpr 29) = s.readReg64 (.gpr 29)


def expectedRandom (s : State) (reply : RandomCompletion) : RandomEvent :=
  ⟨destination s + 8#64, 32,
    reply.bytes.zipIdx.map (fun (_, i) => destination s + 8#64 + BitVec.ofNat 64 i)⟩


structure PublicEq (s u : State) (clockAPI otherClock rngAPI otherRng : Address)
    (clock otherClockReply : Discv5.ShellNow.ARM64.System.Completion)
    (random more : RandomCompletion) : Prop where
  pc : s.pc = u.pc
  stack : s.sp = u.sp
  destination : destination s = destination u
  clockAPI : clockAPI = otherClock
  rngAPI : rngAPI = otherRng
  clockZero : (Discv5.ShellNow.ARM64.System.result .macos clock.value = 0 ↔
    Discv5.ShellNow.ARM64.System.result .macos otherClockReply.value = 0)
  length : random.bytes.length = more.bytes.length
  success : random.status = 0#32 ↔ more.status = 0#32


def Borrowed (s : State) (a : Address) : Prop :=
  (frame s).Contains a ∨ (childFrame s).Contains a ∨ (tick s).Contains a

def FramePreserved (s t : State) : Prop := ∀ a, ¬Borrowed s a → t.mem.cells a = s.mem.cells a


structure Peer (s : State) (a : Address) : Prop where
  caller : ¬ (code s).Contains a
  child : ¬ (childCode s).Contains a
  rngThunk : ¬ (importCode s).Contains a
  rngSlot : ¬ (importSlot s).Contains a
  clockThunk : ¬ (clockImportCode s).Contains a
  clockSlot : ¬ (clockImportSlot s).Contains a
  borrowed : ¬ Borrowed s a

def patch (s : State) (a : Address) (b : BitVec 8) : State := s.setMem (s.mem.write8 a b)


def ExtraSaved (s t : State) : Prop :=
  ∀ r : BitVec 5, r = 18 ∨ r = 25 ∨ r = 26 ∨ r = 27 ∨ r = 28 → t.regs.read r = s.regs.read r

def VectorSaved (s t : State) : Prop :=
  ∀ r : BitVec 5, 8 ≤ r.toNat → r.toNat < 16 → (t.vregs.read r).truncate 64 = (s.vregs.read r).truncate 64


def AccessGranted (s : State) (e : Observation) : Prop :=
  s.mem.canExec e.pc 4 = true ∧
  (∀ a width, e.read = some (a, width) → s.mem.canRead a width = true) ∧
  (∀ a width, e.write = some (a, width) → s.mem.canWrite a width = true)


inductive ClockPrefix (base api stop : Address) (c : Discv5.ShellNow.ARM64.System.Completion) :
    State → List Discv5.ShellNow.ARM64.System.Observation → State → Prop where
  | empty (s : State) : ClockPrefix base api stop c s [] s
  | instruction {s t : State} {ins : Instr} {events : List Discv5.ShellNow.ARM64.System.Observation}
      (running : s.status = .Running) (inside : s.pc ≠ stop) (ordinary : s.pc ≠ api)
      (inCode : (Discv5.ShellNow.ARM64.System.mainRegion .macos {s with pc := base}).Contains s.pc ∨
        (Discv5.ShellNow.ARM64.System.importRegion .macos {s with pc := base}).Contains s.pc)
      (fetched : (Discv5.ShellNow.ARM64.System.program .macos base).fetchMem s.mem s.pc = some ins)
      (next : ClockPrefix base api stop c ((Discv5.ShellNow.ARM64.System.program .macos base).evalInst ins s) events t) :
      ClockPrefix base api stop c s (Discv5.ShellNow.ARM64.System.observe ins s :: events) t
  | boundary {s t : State} {events : List Discv5.ShellNow.ARM64.System.Observation}
      (running : s.status = .Running) (inside : s.pc ≠ stop) (atAPI : s.pc = api)
      (args : Discv5.ShellNow.ARM64.System.CallPermitted .macos s)
      (link : s.readReg64 .lr = Discv5.ShellNow.ARM64.System.resume .macos base)
      (next : ClockPrefix base api stop c (c.state s) events t) :
      ClockPrefix base api stop c s (⟨s.pc, none, none, some (Discv5.ShellNow.ARM64.System.clockCall .macos)⟩ :: events) t

def entropy (s : State) : Region := ⟨destination s + 8#64, 32⟩

def Result (s t : State) (clock : Discv5.ShellNow.ARM64.System.Completion) (random : RandomCompletion) : Prop :=
  t.readReg64 .x0 = (if Discv5.ShellNow.ARM64.System.result .macos clock.value = 0 ∨ random.status ≠ 0#32 then 8#64 else 0#64) ∧
  (Discv5.ShellNow.ARM64.System.result .macos clock.value ≠ 0 → random.status = 0#32 → t.mem.read64 (destination s) = Discv5.ShellNow.ARM64.System.result .macos clock.value ∧
    ∀ i < random.bytes.length, t.mem.read8 (destination s + 8#64 + BitVec.ofNat 64 i) = random.bytes[i]!.toBitVec)

def ambient (s : State) : State :=
  {s with pc := 0, sp := 0, regs := RegFile.empty, vregs := VRegFile.empty, mem := Memory.empty, pstate := PState.zero, fpsr := 0}

def modeledCost (cost : Observation → Nat) (childCost : Discv5.ShellNow.ARM64.System.Observation → Nat) (trace : Transcript) : Nat :=
  (((trace.before ++ trace.after).filter (fun e => e.random.isNone)).map cost).sum +
    ((trace.clock.filter (fun e => e.call.isNone)).map childCost).sum

end Discv5.ShellClock.ARM64.Macos
