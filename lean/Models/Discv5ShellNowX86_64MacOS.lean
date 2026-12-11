import Models.Discv5ShellNowX86_64MacOSImage
import Proofs.Baseline
import Reference.Discv5ShellNowSystem

namespace Discv5.ShellNow.X86_64.MacOS
open X86 Discv5.Baseline

def text (base : Val) : Region := ⟨base, image.length⟩
def importSlot (base : Val) : Region := ⟨base + 0x8c38, 8⟩
def frame (sp : Val) : Region := ⟨sp - 16, 16⟩
def returnSlot (sp : Val) : Region := ⟨sp, 8⟩
def continuation (s : Cpu) : Val := s.mem.readSize .q s.regs.rsp

def fetch (s : Cpu) (n : Nat) : List UInt8 :=
  (List.range n).map (fun j => UInt8.ofNat (s.mem.read (s.rip + BitVec.ofNat 64 j)).toNat)

/-- The synchronous libSystem API may alter System V volatile state. Its own
runtime stack and thread-local storage are outside the modeled call boundary. -/
structure Completion where
  value : Val
  rcx : Val
  rdx : Val
  rsi : Val
  rdi : Val
  r8 : Val
  r9 : Val
  r10 : Val
  r11 : Val
  flags : Flags
  vectors : Xmms
  mxcsr : BitVec 32
  mmx : Mmxs

def Completion.finish (c : Completion) (s : Cpu) : Cpu :=
  {s with
    rip := s.mem.readSize .q s.regs.rsp
    regs := {s.regs with
      rax := c.value
      rcx := c.rcx
      rdx := c.rdx
      rsi := c.rsi
      rdi := c.rdi
      r8 := c.r8
      r9 := c.r9
      r10 := c.r10
      r11 := c.r11
      rsp := s.regs.rsp + 8}
    flags := {c.flags with df := s.flags.df}
    xmm := c.vectors
    mxcsr := (s.mxcsr &&& 0xffffffc0#32) ||| (c.mxcsr &&& 0x3f#32)
    mmx := c.mmx}

structure Observation where
  pc : Val
  width : Nat
  read : Option (Val × Nat)
  write : Option (Val × Nat)
  call : Bool
  deriving DecidableEq

def observe (s : Cpu) (i : Instr) : Observation :=
  match i.op with
  | .push .q _ => ⟨s.rip, i.len, none, some (s.regs.rsp - 8, 8), false⟩
  | .call (.indirect (.mem ea)) => ⟨s.rip, i.len, some (ea.addr s (s.rip + BitVec.ofNat 64 i.len), 8), some (s.regs.rsp - 8, 8), false⟩
  | .pop .q _ | .ret => ⟨s.rip, i.len, some (s.regs.rsp, 8), none, false⟩
  | _ => ⟨s.rip, i.len, none, none, false⟩

inductive Replay (api stop : Val) (c : Completion) : Cpu → List Observation → Cpu → Prop where
  | done (s : Cpu) : Replay api stop c s [] s
  | instruction {s t u : Cpu} {trace : List Observation} (i : Instr)
      (live : s.ms = none) (running : s.rip ≠ stop) (outside : s.rip ≠ api)
      (fetched : decode (fetch s i.len) = some i) (retired : step i s = t)
      (tail : Replay api stop c t trace u) : Replay api stop c s (observe s i :: trace) u
  | clock {s u : Cpu} {trace : List Observation}
      (live : s.ms = none) (atAPI : s.rip = api) (running : s.rip ≠ stop) (clock : s.regs.rdi = 4)
      (tail : Replay api stop c (c.finish s) trace u) :
      Replay api stop c s (⟨api, 0, none, none, true⟩ :: trace) u

def Finished (api : Val) (c : Completion) (s t : Cpu) (trace : List Observation) : Prop :=
  Replay api (continuation s) c s trace t ∧ t.rip = continuation s

end Discv5.ShellNow.X86_64.MacOS
