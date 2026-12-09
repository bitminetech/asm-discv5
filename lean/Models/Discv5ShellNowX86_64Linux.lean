import Models.Discv5ShellNowX86_64LinuxImage
import Proofs.Baseline
import Reference.Discv5ShellNow

namespace Discv5.ShellNow.X86_64.Linux

open X86 Discv5.Baseline

def text (base : Val) : Region := ⟨base, image.length⟩
def frame (sp : Val) : Region := ⟨sp - 24, 24⟩
def timespec (sp : Val) : Region := ⟨(frame sp).base, 16⟩
def returnSlot (sp : Val) : Region := ⟨sp, 8⟩
def continuation (s : Cpu) : Val := s.mem.readSize .q s.regs.rsp

def fetch (s : Cpu) (n : Nat) : List UInt8 :=
  (List.range n).map (fun j => UInt8.ofNat (s.mem.read (s.rip + BitVec.ofNat 64 j)).toNat)

/-- On success Linux writes a normalized native timespec. On error the
sixteen-byte loan bounds any partial copy. The saved flags word abstracts
the caller-clobbered architectural R11 result. -/
inductive ClockCompletion
  | sample (value : Discv5.ShellNow.Timespec) (savedFlags : Val)
  | error (errno : Nat) (positive : 0 < errno) (bounded : errno ≤ 4095)
      (partialWrites : List (Fin 16 × BitVec 8)) (savedFlags : Val)

def ClockCompletion.reply : ClockCompletion → Discv5.ShellNow.Reply
  | .sample v _ => .time v
  | .error n pos bounded _ _ => .error n pos bounded

def ClockCompletion.saved : ClockCompletion → Val
  | .sample _ saved => saved
  | .error _ _ _ _ saved => saved

def ClockCompletion.writeOffsets : ClockCompletion → List (Fin 16)
  | .sample .. => List.finRange 16
  | .error _ _ _ bytes _ => bytes.map Prod.fst

def ClockCompletion.writeMemory (p : Val) (m : Mem) : ClockCompletion → Mem
  | .sample v _ =>
    (m.writeSize .q p v.seconds).writeSize .q (p + 8) v.nanoseconds
  | .error _ _ _ bytes _ =>
    bytes.foldl (fun data (i, byte) => data.write (p + BitVec.ofNat 64 i.val) byte) m

/-- Number 228, CLOCK_MONOTONIC, and the live stack-frame pointer. This
atomic completion assumes normal user-mode return with no callbacks,
ownership transfer or further accesses after the synchronous copy. -/
def completeClock (c : ClockCompletion) (s : Cpu) : Cpu :=
  {s with
    regs := {s.regs with rax := c.reply.status, rcx := s.rip + 2, r11 := c.saved}
    rip := s.rip + 2
    mem := c.writeMemory s.regs.rsi s.mem}

structure ClockCall where
  number : Val
  clock : Val
  buffer : Val

structure Observation where
  pc : Val
  width : Nat
  read : Option (Val × Nat)
  call : Option ClockCall
  kernelWrites : List Val

def userEvent (s : Cpu) (i : Slot) : Observation :=
  ⟨s.rip, width i,
    if i = 9 then some (s.regs.rsp, 8)
    else if i = 10 then some (s.regs.rsp + 8, 8)
    else if i = 16 then some (s.regs.rsp, 8) else none, none, []⟩

def clockEvent (s : Cpu) (c : ClockCompletion) : Observation :=
  ⟨s.rip, 2, none, some ⟨s.regs.rax, s.regs.rdi, s.regs.rsi⟩,
    c.writeOffsets.map (fun i => s.regs.rsi + BitVec.ofNat 64 i.val)⟩

inductive Replay (c : ClockCompletion) (base sp stop : Val) :
    Cpu → List Observation → Cpu → Prop where
  | done (s : Cpu) : Replay c base sp stop s [] s
  | ordinary {s t u : Cpu} {trace : List Observation} (i : Slot) (insn : Instr)
      (live : s.ms = none)
      (running : s.rip ≠ stop) (pc : s.rip = pcAt base i)
      (localStep : i ≠ trapSlot)
      (bytes : fetch s (width i) = bytesAt i)
      (decoded : decode (fetch s (width i)) = some (.user insn))
      (retired : step insn s = t) (tail : Replay c base sp stop t trace u) :
      Replay c base sp stop s (userEvent s i :: trace) u
  | clock {s u : Cpu} {trace : List Observation}
      (live : s.ms = none)
      (running : s.rip ≠ stop) (pc : s.rip = pcAt base trapSlot)
      (bytes : fetch s 2 = bytesAt trapSlot) (decoded : decode (fetch s 2) = some .clockTrap)
      (number : s.regs.rax = 228) (clockId : s.regs.rdi = 1)
      (buffer : s.regs.rsi = (timespec sp).base)
      (tail : Replay c base sp stop (completeClock c s) trace u) :
      Replay c base sp stop s (clockEvent s c :: trace) u

def Finished (c : ClockCompletion) (s t : Cpu) (trace : List Observation) : Prop :=
  Replay c s.rip s.regs.rsp (continuation s) s trace t ∧ t.rip = continuation s

end Discv5.ShellNow.X86_64.Linux
