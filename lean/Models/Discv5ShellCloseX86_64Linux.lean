import Models.Discv5ShellCloseX86_64LinuxImage
import Reference.Discv5ShellCloseLinux

namespace Discv5.ShellClose.X86_64.Linux

open X86 Discv5.Baseline Discv5.ShellClose.Linux

def text (base : Val) : Region := ⟨base, image.length⟩
def context (s : Cpu) : Region := ⟨s.regs.rdi, 64⟩
def socketRegion (s : Cpu) : Region := ⟨s.regs.rdi, 8⟩
def returnSlot (s : Cpu) : Region := ⟨s.regs.rsp, 8⟩
def continuation (s : Cpu) : Val := s.mem.readSize .q s.regs.rsp
def found (s : Cpu) : Val := s.mem.readSize .q s.regs.rdi

def fetch (s : Cpu) (n : Nat) : List UInt8 :=
  (List.range n).map (fun j => UInt8.ofNat (s.mem.read (s.rip + BitVec.ofNat 64 j)).toNat)

structure CloseCompletion where
  reply : Completion
  savedFlags : Val

def completeClose (c : CloseCompletion) (s : Cpu) : Cpu :=
  {s with
    regs := {s.regs with rax := c.reply.status, rcx := s.rip + 2, r11 := c.savedFlags}
    rip := s.rip + 2}

structure Call where
  number : Val
  descriptor : Val
  deriving DecidableEq

structure Observation where
  pc : Val
  width : Nat
  slot : Slot
  read : Option (Val × Nat)
  write : Option (Val × Nat)
  call : Option Call
  deriving DecidableEq

def userEvent (s : Cpu) (i : Slot) : Observation :=
  ⟨s.rip, width i, i, if i = 0 then some (s.regs.rdi, 8)
    else if i = 8 then some (s.regs.rsp, 8) else none,
    if i = 3 then some (s.regs.rdi, 8) else none, none⟩

def closeEvent (s : Cpu) : Observation :=
  ⟨s.rip, 2, trapSlot, none, none, some ⟨s.regs.rax, s.regs.rdi⟩⟩

inductive Replay (c : CloseCompletion) (base stop : Val) :
    Cpu → List Observation → Cpu → Prop where
  | done (s : Cpu) : Replay c base stop s [] s
  | ordinary {s t u : Cpu} {trace : List Observation} (i : Slot) (insn : Instr)
      (live : s.ms = none)
      (running : s.rip ≠ stop) (pc : s.rip = pcAt base i)
      (localStep : i ≠ trapSlot)
      (bytes : fetch s (width i) = bytesAt i)
      (decoded : decode (fetch s (width i)) = some (.user insn))
      (retired : step insn s = t) (tail : Replay c base stop t trace u) :
      Replay c base stop s (userEvent s i :: trace) u
  | close {s u : Cpu} {trace : List Observation}
      (live : s.ms = none)
      (running : s.rip ≠ stop) (pc : s.rip = pcAt base trapSlot)
      (bytes : fetch s 2 = bytesAt trapSlot) (decoded : decode (fetch s 2) = some .closeTrap)
      (number : s.regs.rax = 3#64)
      (tail : Replay c base stop (completeClose c s) trace u) :
      Replay c base stop s (closeEvent s :: trace) u

def Finished (c : CloseCompletion) (s t : Cpu) (trace : List Observation) : Prop :=
  Replay c s.rip (continuation s) s trace t ∧ t.rip = continuation s

end Discv5.ShellClose.X86_64.Linux
