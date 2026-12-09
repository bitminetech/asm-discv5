import Models.Discv5ShellClockX86_64LinuxImage
import Requirements.Discv5ShellNowX86_64Linux
import Reference.Discv5ShellClockRISCV64Linux

namespace Discv5.ShellClock.X86_64.Linux

open X86 Discv5.Baseline
open Discv5.ShellClock.RISCV64.Linux (RandomReply)
open Discv5.ShellNow.X86_64.Linux (Grants ClockCompletion)

def text (base : Val) : Region := ⟨base, image.length⟩
def childBase (base : Val) : Val := base - 64#64
def childText (base : Val) : Region := ⟨childBase base, Discv5.ShellNow.X86_64.Linux.image.length⟩
def frame (sp : Val) : Region := ⟨sp - 88#64, 88⟩
def output (s : Cpu) : Val := s.regs.rdi
def tick (s : Cpu) : Region := ⟨output s, 40⟩
def entropy (s : Cpu) : Region := ⟨output s + 8#64, 32⟩
def returnSlot (sp : Val) : Region := ⟨sp, 8⟩
def continuation (s : Cpu) : Val := s.mem.readSize .q s.regs.rsp

def fetch (s : Cpu) (n : Nat) : List UInt8 :=
  (List.range n).map (fun j => UInt8.ofNat (s.mem.read (s.rip + BitVec.ofNat 64 j)).toNat)

/-- Linux completes the bounded private copy synchronously and releases the
loan before execution resumes. The syscall-clobbered R11 value is public
architectural state, not entropy output. -/
structure RandomCompletion where
  reply : RandomReply
  savedFlags : Val

def RandomCompletion.writeMemory (r : RandomCompletion) (p : Val) (m : Mem) : Mem :=
  r.reply.bytes.zipIdx.foldl (fun memory (byte, i) => memory.write (p + BitVec.ofNat 64 i) byte.toBitVec) m

def completeRandom (r : RandomCompletion) (s : Cpu) : Cpu :=
  {s with
    regs := {s.regs with rax := r.reply.status, rcx := s.rip + 2, r11 := r.savedFlags}
    rip := s.rip + 2
    mem := r.writeMemory s.regs.rdi s.mem}

structure Entry (g : Grants) (s : Cpu) : Prop where
  loaded : ∀ i < image.length, s.mem.read (s.rip + BitVec.ofNat 64 i) = image[i]!.toBitVec
  childLoaded : ∀ i < Discv5.ShellNow.X86_64.Linux.image.length,
    s.mem.read (childBase s.rip + BitVec.ofNat 64 i) = Discv5.ShellNow.X86_64.Linux.image[i]!.toBitVec
  live : s.ms = none
  codeRoom : 64 ≤ s.rip.toNat
  stackAligned : s.regs.rsp.toNat % 16 = 8
  stackRoom : 88 ≤ s.regs.rsp.toNat
  codeValid : (text s.rip).Valid
  childCodeValid : (childText s.rip).Valid
  frameValid : (frame s.regs.rsp).Valid
  tickValid : (tick s).Valid
  returnValid : (returnSlot s.regs.rsp).Valid
  frameTickApart : (frame s.regs.rsp).Disjoint (tick s)
  codeApart : ∀ r ∈ [frame s.regs.rsp, tick s], (text s.rip).Disjoint r ∧ (childText s.rip).Disjoint r
  returnFrameApart : (returnSlot s.regs.rsp).Disjoint (frame s.regs.rsp)
  returnTickApart : (returnSlot s.regs.rsp).Disjoint (tick s)
  codeGrant : ∀ a, (text s.rip).Contains a ∨ (childText s.rip).Contains a → g.executable a ∧ canonical a = true
  readGrant : ∀ a, (frame s.regs.rsp).Contains a ∨ (returnSlot s.regs.rsp).Contains a → g.readable a ∧ canonical a = true
  writeGrant : ∀ a, (frame s.regs.rsp).Contains a ∨ (tick s).Contains a → g.writable a ∧ canonical a = true
  resumeSP : canonical (s.regs.rsp + 8) = true
  resume : canonical (continuation s) = true ∧ g.executable (continuation s)
  returnOutside : ¬ (text s.rip).Contains (continuation s) ∧ ¬ (childText s.rip).Contains (continuation s)

structure RandomCall where
  number : Val
  destination : Val
  length : Val
  flags : Val
  touched : List Val
  deriving DecidableEq

structure Observation where
  pc : Val
  width : Nat
  read : Option (Val × Nat)
  write : Option (Val × Nat)
  random : Option RandomCall
  deriving DecidableEq

def observe (s : Cpu) (i : Slot) : Observation :=
  ⟨s.rip, width i,
    if 23 ≤ i.val then some (s.regs.rsp, 8) else none,
    if i.val < 6 ∨ i = callSlot then some (s.regs.rsp - 8#64, 8)
      else if i.val = 12 then some (s.regs.rbx, 8) else none,
    none⟩

def randomEvent (s : Cpu) (r : RandomCompletion) : Observation :=
  ⟨s.rip, 2, none, none, some ⟨s.regs.rax, s.regs.rdi, s.regs.rsi, s.regs.rdx,
    r.reply.bytes.zipIdx.map (fun (_, i) => s.regs.rdi + BitVec.ofNat 64 i)⟩⟩

inductive Replay (r : RandomCompletion) (base stop dest : Val) : Cpu → List Observation → Cpu → Prop where
  | done (s : Cpu) : Replay r base stop dest s [] s
  | ordinary {s t u : Cpu} {trace : List Observation} (i : Slot) (insn : Instr)
      (live : s.ms = none) (running : s.rip ≠ stop) (pc : s.rip = pcAt base i)
      (localStep : i ≠ trapSlot) (bytes : fetch s (width i) = bytesAt i)
      (decoded : decode (fetch s (width i)) = some (.user insn))
      (retired : step insn s = t) (tail : Replay r base stop dest t trace u) :
      Replay r base stop dest s (observe s i :: trace) u
  | random {s u : Cpu} {trace : List Observation}
      (live : s.ms = none) (running : s.rip ≠ stop) (pc : s.rip = pcAt base trapSlot)
      (bytes : fetch s 2 = bytesAt trapSlot) (decoded : decode (fetch s 2) = some .randomTrap)
      (number : s.regs.rax = 318) (destination : s.regs.rdi = dest + 8#64) (length : s.regs.rsi = 32)
      (flags : s.regs.rdx = 0) (tail : Replay r base stop dest (completeRandom r s) trace u) :
      Replay r base stop dest s (randomEvent s r :: trace) u

structure Transcript where
  before : List Observation
  clock : List Discv5.ShellNow.X86_64.Linux.Observation
  after : List Observation

def Transcript.length (trace : Transcript) : Nat := trace.before.length + trace.clock.length + trace.after.length

inductive Completed (s : Cpu) (clock : ClockCompletion) (random : RandomCompletion) : Cpu → Transcript → Prop where
  | returned {a b t : Cpu} {before after : List Observation} {events : List Discv5.ShellNow.X86_64.Linux.Observation} :
      Replay random s.rip (continuation s) (output s) s before a → a.rip = childBase s.rip →
      Discv5.ShellNow.X86_64.Linux.Finished clock a b events →
      Replay random s.rip (continuation s) (output s) b after t → t.rip = continuation s →
      Completed s clock random t ⟨before, events, after⟩

end Discv5.ShellClock.X86_64.Linux
