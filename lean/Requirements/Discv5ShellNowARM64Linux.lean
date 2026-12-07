import Models.Discv5ShellNowARM64LinuxImage
import Requirements.Discv5ShellSockaddrARM64
import Reference.Discv5ShellNow

namespace Discv5.ShellNow.ARM64.Linux

open Arm64 Discv5.Baseline
open Discv5.ShellSockaddr.ARM64 (Span Within)

def continuation (s : State) : Address := s.readReg64 .lr
def buffer (s : State) : Address := s.sp - 16#64

/-- A single synchronous Linux AArch64 monotonic-clock completion. On error
the kernel may already have written bytes of the leased timespec. The reply
contains all writes and leaves no pending kernel access. -/
structure Completion where
  reply : Discv5.ShellNow.Reply
  partialWrites : List (Fin 16 × BitVec 8)

def Completion.writes (c : Completion) : List (Fin 16 × BitVec 8) :=
  match c.reply with
  | .time sample => List.ofFn fun i =>
    ⟨i, if i.val < 8 then sample.seconds.extractLsb' (8 * i.val) 8
      else sample.nanoseconds.extractLsb' (8 * (i.val - 8)) 8⟩
  | .error .. => c.partialWrites

def Completion.memory (c : Completion) (m : Memory) (atAddr : Address) : Memory :=
  match c.reply with
  | .time sample => (m.write64 atAddr sample.seconds).write64 (atAddr + 8#64) sample.nanoseconds
  | .error .. => c.partialWrites.foldl (fun previous (i, value) =>
      previous.write8 (atAddr + BitVec.ofNat 64 i.val) value) m

def clockBoundary (c : Completion) (s : State) : State :=
  if s.readReg64 (.gpr 8) = 113#64 ∧ s.readReg64 .x0 = 1#64 ∧
    s.readReg64 .x1 = s.sp ∧ s.mem.canWrite s.sp 16 = true then
    ((s.setMem (c.memory s.mem s.sp)).writeReg64 .x0 c.reply.status).advancePC
  else s.setStatus (.Exception "invalid clock_gettime boundary")

def program (base : Address) (c : Completion) : Program := Program.ofWords base words [] (clockBoundary c)

structure Entry (s : State) : Prop where
  imageLoaded : ImageLoaded s.pc s.mem
  running : s.status = .Running
  codeValid : Region.Valid ⟨s.pc, 68⟩
  stackRoom : 16 ≤ s.sp.toNat
  stackAligned : s.sp.toNat % 16 = 0
  stackRead : s.mem.canRead (buffer s) 16 = true
  stackWrite : s.mem.canWrite (buffer s) 16 = true
  codeApart : ∀ a, Within s.pc 68 a → ¬ Within (buffer s) 16 a
  returnOutside : ¬ Within s.pc 68 (continuation s)
  returnAligned : (continuation s).toNat % 4 = 0
  returnExecutable : s.mem.canExec (continuation s) 4 = true

structure ClockEvent where
  number : Address
  id : Address
  timespec : Address
  touched : List Address
  deriving DecidableEq

structure Observation where
  pc : Address
  read : Option (Address × Nat)
  call : Option ClockEvent
  deriving DecidableEq

def observe (c : Completion) (ins : Instr) (s : State) : Observation :=
  match ins with
  | .ldp .W64 false _ _ mode => ⟨s.pc, some ((evalAddrMode s mode).1, 16), none⟩
  | .system false 0 => ⟨s.pc, none, some ⟨s.readReg64 (.gpr 8), s.readReg64 .x0, s.readReg64 .x1,
      c.writes.map (fun (i, _) => s.readReg64 .x1 + BitVec.ofNat 64 i.val)⟩⟩
  | _ => ⟨s.pc, none, none⟩

/-- Execution stops at the first ABI return to the executable continuation. -/
inductive Returned (base stop : Address) (c : Completion) : State → List Observation → State → Prop
  | done {s : State} (atReturn : s.pc = stop) : Returned base stop c s [] s
  | next {s t : State} {ins : Instr} {tail : List Observation}
      (live : s.status = .Running) (inside : s.pc ≠ stop)
      (fetch : (program base c).fetchMem s.mem s.pc = some ins)
      (step : Returned base stop c ((program base c).evalInst ins s) tail t) :
      Returned base stop c s (observe c ins s :: tail) t

def Granted (s : State) (e : Observation) : Prop :=
  Span s.pc 68 e.pc 4 ∧ s.mem.canExec e.pc 4 = true ∧
  (∀ a width, e.read = some (a, width) →
    Span (buffer s) 16 a width ∧ s.mem.canRead a width = true) ∧
  (∀ syscall, e.call = some syscall → syscall.number = 113#64 ∧ syscall.id = 1#64 ∧
    syscall.timespec = buffer s ∧ s.mem.canWrite syscall.timespec 16 = true ∧
    ∀ a ∈ syscall.touched, Within (buffer s) 16 a)

def ABI (s t : State) : Prop :=
  t.pc = continuation s ∧ t.status = .Running ∧ t.sp = s.sp ∧
  ∀ r : BitVec 5, r ≠ 0 → r ≠ 1 → r ≠ 8 → r ≠ 9 → r ≠ 10 → r ≠ 11 →
    t.regs.read r = s.regs.read r

def Effects (s t : State) : Prop :=
  {t with pc := 0, regs := RegFile.empty, mem := Memory.empty} =
  {s with pc := 0, regs := RegFile.empty, mem := Memory.empty}

def SamePublic (c d : Completion) (s u : State) : Prop :=
  s.pc = u.pc ∧ s.sp = u.sp ∧ continuation s = continuation u ∧ c = d

def publicCost (cost : Observation → Nat) (mul div : Address → Address → Nat)
    (c : Completion) (trace : List Observation) : Nat :=
  ((trace.filter (fun e => e.call.isNone)).map cost).sum +
    match c.reply with
    | .time sample => mul sample.seconds 1000 + div sample.nanoseconds 1000000
    | .error .. => 0

def requirements : Requirements where
  image := image
  reference := ∀ c s t events, Entry s → Returned s.pc (continuation s) c s events t →
    t.readReg64 .x0 = Discv5.ShellNow.reference c.reply
  abi := ∀ c s t events, Entry s → Returned s.pc (continuation s) c s events t → ABI s t
  memorySafety := ∀ c s t events, Entry s → Returned s.pc (continuation s) c s events t →
    (∀ e ∈ events, Granted s e) ∧
    (∀ a, ¬ Within (buffer s) 16 a → t.mem.cells a = s.mem.cells a)
  termination := ∀ c s, Entry s → ∃ t events, Returned s.pc (continuation s) c s events t ∧
    events.length ≤ 17 ∧ ∀ u other, Returned s.pc (continuation s) c s other u → u = t ∧ other = events
  concurrency := ∀ c s u t events, Entry s → Entry u → SamePublic c c s u →
    Returned s.pc (continuation s) c s events t → ∃ v,
      Returned u.pc (continuation u) c u events v ∧ v.readReg64 .x0 = t.readReg64 .x0 ∧
        ∀ a, ¬ Within (buffer u) 16 a → v.mem.cells a = u.mem.cells a
  publicTrace := ∀ c d s u t v events other, Entry s → Entry u → SamePublic c d s u →
    Returned s.pc (continuation s) c s events t → Returned u.pc (continuation u) d u other v →
      events = other
  disclosure := ∀ c d s u t v events other, Entry s → Entry u → SamePublic c d s u →
    Returned s.pc (continuation s) c s events t → Returned u.pc (continuation u) d u other v →
      t.readReg64 .x0 = v.readReg64 .x0
  timing := ∀ cost mul div c d s u t v events other, Entry s → Entry u → SamePublic c d s u →
    Returned s.pc (continuation s) c s events t → Returned u.pc (continuation u) d u other v →
      publicCost cost mul div c events = publicCost cost mul div d other
  effects := ∀ c s t events, Entry s → Returned s.pc (continuation s) c s events t →
    Effects s t ∧ events.filterMap Observation.call = [⟨113, 1, buffer s,
      c.writes.map (fun (i, _) => buffer s + BitVec.ofNat 64 i.val)⟩]

end Discv5.ShellNow.ARM64.Linux
