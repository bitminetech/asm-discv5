import Models.Discv5ShellNowX86_64WindowsImage
import Proofs.Baseline
import Reference.Discv5ShellNowSystem

namespace Discv5.ShellNow.X86_64.Windows
open X86 Discv5.Baseline

def text (base : Val) : Region := ⟨base, image.length⟩
def importCode (base : Val) : Region := ⟨base + 0xf40, importImage.length⟩
def importSlot (base : Val) : Region := ⟨base + 0x2408, 8⟩
def frame (sp : Val) : Region := ⟨sp - 48, 48⟩
def home (sp : Val) : Region := ⟨sp - 40, 32⟩
def output (sp : Val) : Region := ⟨sp - 8, 8⟩
def returnSlot (sp : Val) : Region := ⟨sp, 8⟩
def continuation (s : Cpu) : Val := s.mem.readSize .q s.regs.rsp

def fetch (s : Cpu) (n : Nat) : List UInt8 :=
  (List.range n).map (fun j => UInt8.ofNat (s.mem.read (s.rip + BitVec.ofNat 64 j)).toNat)

/-- The named system API may change the native volatile state and the 32-byte
home area. The synchronous API writes the unsigned sample through its output pointer. -/
structure Completion where
  value : Val
  rax : Val
  rcx : Val
  rdx : Val
  r8 : Val
  r9 : Val
  r10 : Val
  r11 : Val
  flags : Flags
  vectors : Xmms
  mxcsr : BitVec 32
  mmx : Mmxs
  homeWrites : List (Fin 32 × BitVec 8)

def Completion.writeHome (c : Completion) (rsp : Val) (m : Mem) : Mem :=
  c.homeWrites.foldl (fun data (i, byte) => data.write (rsp + 8 + BitVec.ofNat 64 i.val) byte) m

def Completion.finishMemory (c : Completion) (s : Cpu) : Mem :=
  (c.writeHome s.regs.rsp s.mem).writeSize .q s.regs.rcx c.value

def Completion.finish (c : Completion) (s : Cpu) : Cpu :=
  {s with
    rip := s.mem.readSize .q s.regs.rsp
    regs := {s.regs with
      rax := c.rax
      rcx := c.rcx
      rdx := c.rdx
      r8 := c.r8
      r9 := c.r9
      r10 := c.r10
      r11 := c.r11
      rsp := s.regs.rsp + 8}
    flags := {c.flags with df := s.flags.df}
    xmm := {c.vectors with
      xmm6 := s.xmm.xmm6
      xmm7 := s.xmm.xmm7
      xmm8 := s.xmm.xmm8
      xmm9 := s.xmm.xmm9
      xmm10 := s.xmm.xmm10
      xmm11 := s.xmm.xmm11
      xmm12 := s.xmm.xmm12
      xmm13 := s.xmm.xmm13
      xmm14 := s.xmm.xmm14
      xmm15 := s.xmm.xmm15}
    mxcsr := (s.mxcsr &&& 0xffffffc0#32) ||| (c.mxcsr &&& 0x3f#32)
    mmx := c.mmx
    mem := c.finishMemory s}

structure Observation where
  pc : Val
  width : Nat
  read : Option (Val × Nat)
  write : Option (Val × Nat)
  call : Bool
  apiWrites : List Val
  deriving DecidableEq

def observe (s : Cpu) (i : Instr) : Observation :=
  match i.op with
  | .call _ => ⟨s.rip, i.len, none, some (s.regs.rsp - 8, 8), false, []⟩
  | .jmp (.indirect _) => ⟨s.rip, i.len, some (s.rip + 6 + 5314, 8), none, false, []⟩
  | .mov .q (.reg .rax) (.mem _) => ⟨s.rip, i.len, some (s.regs.rsp + 32, 8), none, false, []⟩
  | .ret => ⟨s.rip, i.len, some (s.regs.rsp, 8), none, false, []⟩
  | _ => ⟨s.rip, i.len, none, none, false, []⟩

def observeAPI (c : Completion) (s : Cpu) : Observation :=
  ⟨s.rip, 0, none, some (s.regs.rcx, 8), true,
    c.homeWrites.map (fun (i, _) => s.regs.rsp + 8 + BitVec.ofNat 64 i.val)⟩

inductive Replay (api stop : Val) (c : Completion) : Cpu → List Observation → Cpu → Prop where
  | done (s : Cpu) : Replay api stop c s [] s
  | instruction {s t u : Cpu} {trace : List Observation} (i : Instr)
      (live : s.ms = none) (running : s.rip ≠ stop) (outside : s.rip ≠ api)
      (fetched : decode (fetch s i.len) = some i) (retired : step i s = t)
      (tail : Replay api stop c t trace u) : Replay api stop c s (observe s i :: trace) u
  | clock {s u : Cpu} {trace : List Observation}
      (live : s.ms = none) (atAPI : s.rip = api) (running : s.rip ≠ stop)
      (outputPtr : s.regs.rcx = s.regs.rsp + 40)
      (tail : Replay api stop c (c.finish s) trace u) :
      Replay api stop c s (observeAPI c s :: trace) u

def Finished (api : Val) (c : Completion) (s t : Cpu) (trace : List Observation) : Prop :=
  Replay api (continuation s) c s trace t ∧ t.rip = continuation s

end Discv5.ShellNow.X86_64.Windows
