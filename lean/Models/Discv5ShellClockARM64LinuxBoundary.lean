import Models.Discv5ShellClockARM64LinuxImage
import Reference.Discv5ShellClockRISCV64Linux
import Requirements.Discv5ShellNowARM64Linux

namespace Discv5.ShellClock.ARM64.Linux

open Arm64 Discv5.Baseline
open Discv5.ShellClock.RISCV64.Linux (RandomReply)

/-- The Linux syscall is synchronous. Its completion returns the 32-byte
lease before the next instruction and may have copied a bounded prefix on
failure. Entropy bytes are caller-private and are not syscall observations. -/
def randomMemory (reply : RandomReply) (memory : Memory) (address : Address) : Memory :=
  reply.bytes.zipIdx.foldl (fun m (byte, i) =>
    m.write8 (address + BitVec.ofNat 64 i) byte.toBitVec) memory

def randomBoundary (reply : RandomReply) (s : State) : State :=
  if s.readReg64 (.gpr 8) = 278#64 ∧ s.readReg64 .x1 = 32#64 ∧
      s.readReg64 .x2 = 0#64 ∧ s.mem.canWrite (s.readReg64 .x0) 32 = true then
    ((s.setMem (randomMemory reply s.mem (s.readReg64 .x0))).writeReg64 .x0 reply.status).advancePC
  else s.setStatus (.Exception "invalid getrandom boundary")

theorem randomBoundary_valid (reply : RandomReply) (s : State)
    (number : s.readReg64 (.gpr 8) = 278#64)
    (length : s.readReg64 .x1 = 32#64)
    (flags : s.readReg64 .x2 = 0#64)
    (lease : s.mem.canWrite (s.readReg64 .x0) 32 = true) :
    randomBoundary reply s =
      ((s.setMem (randomMemory reply s.mem (s.readReg64 .x0))).writeReg64 .x0 reply.status).advancePC := by
  unfold randomBoundary
  rw [if_pos ⟨number, length, flags, lease⟩]

def program (base : Address) (reply : RandomReply) : Program :=
  Program.ofWords base words [] (randomBoundary reply)

def sitePC (base : Address) (site : Nat) : Address :=
  base + BitVec.ofNat 64 (4 * site)

def childBase (base : Address) : Address := base - 80#64

def continuation (s : State) : Address := s.readReg64 .lr

def destination (s : State) : Address := s.readReg64 .x0

def frame (s : State) : Region := ⟨s.sp - 64#64, 64⟩

def childFrame (s : State) : Region := ⟨s.sp - 80#64, 16⟩

def tick (s : State) : Region := ⟨destination s, 40⟩

def ImageLoaded (base : Address) (memory : Memory) : Prop :=
  ∀ site : Fin 24, (sitePC base site.val).toNat % 4 = 0 ∧ memory.canExec (sitePC base site.val) 4 = true ∧
    memory.read32 (sitePC base site.val) = words[site.val]!

def code (s : State) : Region := ⟨s.pc, 96⟩
def childCode (s : State) : Region := ⟨childBase s.pc, 68⟩

def entropy (s : State) : Region := ⟨destination s + 8#64, 32⟩

/-- The caller owns the Tick and the two stack frames for the duration of
both synchronous operations. The code images and return continuation stay
executable and disjoint from writable regions. -/
structure Entry (s : State) : Prop where
  running : s.status = .Running
  image : ImageLoaded s.pc s.mem
  childImage : Discv5.ShellNow.ARM64.Linux.ImageLoaded (childBase s.pc) s.mem
  codeRoom : 80 ≤ s.pc.toNat
  codeValid : (code s).Valid
  childValid : (childCode s).Valid
  stackRoom : 80 ≤ s.sp.toNat
  stackAligned : s.sp.toNat % 16 = 0
  frameValid : (frame s).Valid
  childFrameValid : (childFrame s).Valid
  tickValid : (tick s).Valid
  tickAligned : (destination s).toNat % 8 = 0
  frameRead : s.mem.canRead (frame s).base 64 = true
  frameWrite : s.mem.canWrite (frame s).base 64 = true
  childRead : s.mem.canRead (childFrame s).base 16 = true
  childWrite : s.mem.canWrite (childFrame s).base 16 = true
  tickWrite : s.mem.canWrite (tick s).base 40 = true
  framesApart : (frame s).Disjoint (childFrame s)
  tickFrameApart : (tick s).Disjoint (frame s)
  tickChildApart : (tick s).Disjoint (childFrame s)
  codeApart : ∀ r ∈ [frame s, childFrame s, tick s],
    (code s).Disjoint r ∧ (childCode s).Disjoint r
  returnAligned : (continuation s).toNat % 4 = 0
  returnExecutable : s.mem.canExec (continuation s) 4 = true
  returnOutside : ¬ (code s).Contains (continuation s) ∧ ¬ (childCode s).Contains (continuation s)
  returnStable : ∀ i < 4, let a := continuation s + BitVec.ofNat 64 i
    ¬ (frame s).Contains a ∧ ¬ (childFrame s).Contains a ∧ ¬ (tick s).Contains a

def Restored (s t : State) : Prop :=
  t.readReg64 (.gpr 19) = s.readReg64 (.gpr 19) ∧
  t.readReg64 (.gpr 20) = s.readReg64 (.gpr 20) ∧
  t.readReg64 (.gpr 21) = s.readReg64 (.gpr 21) ∧
  t.readReg64 (.gpr 22) = s.readReg64 (.gpr 22) ∧
  t.readReg64 (.gpr 23) = s.readReg64 (.gpr 23) ∧
  t.readReg64 (.gpr 24) = s.readReg64 (.gpr 24) ∧
  t.readReg64 (.gpr 29) = s.readReg64 (.gpr 29)

structure RandomEvent where
  number : Address
  destination : Address
  length : Address
  flags : Address
  touched : List Address
  deriving DecidableEq

structure Observation where
  pc : Address
  read : Option (Address × Nat)
  write : Option (Address × Nat)
  random : Option RandomEvent
  deriving DecidableEq

def observe (reply : RandomReply) (s : State) (i : Instr) : Observation :=
  match i with
  | .system false 0 => ⟨s.pc, none, none, some ⟨s.readReg64 (.gpr 8), s.readReg64 .x0,
      s.readReg64 .x1, s.readReg64 .x2, reply.bytes.zipIdx.map (fun (_, n) =>
        s.readReg64 .x0 + BitVec.ofNat 64 n)⟩⟩
  | .str width _ mode => ⟨s.pc, none, some ((evalAddrMode s mode).1, width.bytes), none⟩
  | .stp .W64 _ _ mode => ⟨s.pc, none, some ((evalAddrMode s mode).1, 16), none⟩
  | .stp .W32 _ _ mode => ⟨s.pc, none, some ((evalAddrMode s mode).1, 8), none⟩
  | .ldp .W64 _ _ _ mode => ⟨s.pc, some ((evalAddrMode s mode).1, 16), none, none⟩
  | .ldp .W32 _ _ _ mode => ⟨s.pc, some ((evalAddrMode s mode).1, 8), none, none⟩
  | _ => ⟨s.pc, none, none, none⟩

inductive Replay (base stop : Address) (reply : RandomReply) : State → List Observation → State → Prop where
  | done (s : State) : Replay base stop reply s [] s
  | next {s t : State} {ins : Instr} {events : List Observation} (site : Fin 24) :
      s.status = .Running → s.pc ≠ stop → s.pc = sitePC base site.val →
      (program base reply).fetchMem s.mem s.pc = some ins →
      Replay base stop reply ((program base reply).evalInst ins s) events t →
      Replay base stop reply s (observe reply s ins :: events) t

structure Transcript where
  before : List Observation
  clock : List Discv5.ShellNow.ARM64.Linux.Observation
  after : List Observation

def Transcript.length (trace : Transcript) : Nat :=
  trace.before.length + trace.clock.length + trace.after.length

/-- The nested event is the registered clock helper's actual returned
execution, not an unconstrained replacement for its result. -/
inductive Completed (initial : State) (clock : Discv5.ShellNow.ARM64.Linux.Completion)
    (reply : RandomReply) : State → Transcript → Prop where
  | returned {a b t : State} {before after : List Observation}
      {clockEvents : List Discv5.ShellNow.ARM64.Linux.Observation} :
      Replay initial.pc (continuation initial) reply initial before a →
      a.pc = childBase initial.pc → a.readReg64 .lr = sitePC initial.pc 8 →
      Discv5.ShellNow.ARM64.Linux.Returned a.pc (sitePC initial.pc 8) clock a clockEvents b →
      Replay initial.pc (continuation initial) reply b after t →
      t.pc = continuation initial →
      Completed initial clock reply t ⟨before, clockEvents, after⟩

end Discv5.ShellClock.ARM64.Linux
