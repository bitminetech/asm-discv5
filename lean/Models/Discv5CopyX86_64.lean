import X86.Semantics
import Models.Discv5CopyImage

namespace Discv5.Copy.X86_64
open X86

def loadCounter : Instr := ⟨.mov .q (.reg .rcx) (.reg .rdx), 3⟩
def copyBytes : Instr := ⟨.repstrop .rep .movs .b, 2⟩
def setResult : Instr := ⟨.mov .q (.reg .rax) (.reg .rdi), 3⟩
def ret : Instr := ⟨.ret, 1⟩

def decode : List UInt8 → Option Instr
  | 0x48 :: 0x89 :: 0xd1 :: _ => some loadCounter
  | 0xf3 :: 0xa4 :: _ => some copyBytes
  | 0x48 :: 0x89 :: 0xf8 :: _ => some setResult
  | 0xc3 :: _ => some ret
  | _ => none

def offsets : List Nat := [0, 3, 5, 8]
def instructions : List Instr := [loadCounter, copyBytes, setResult, ret]

def memoryImage (base : Val) (memory : Mem) : List UInt8 :=
  (List.range Image.x86_64.length).map fun i => UInt8.ofBitVec (memory.read (base + BitVec.ofNat 64 i))

def ImageLoaded (base : Val) (memory : Mem) : Prop := memoryImage base memory = Image.x86_64

def fetch (base : Val) (s : Cpu) : Option Instr :=
  let offset := (s.rip - base).toNat
  if offset ∈ offsets then decode ((memoryImage base s.mem).drop offset) else none

structure Observation where
  fetch : Val
  width : Nat
  read : Option (Val × Nat) := none
  write : Option Val := none
  deriving DecidableEq

def observe (s : Cpu) (instruction : Instr) : Observation :=
  match instruction.op with
  | .repstrop .rep .movs .b =>
    if s.regs.rcx = 0 then ⟨s.rip, instruction.len, none, none⟩
    else ⟨s.rip, instruction.len, some (s.regs.rsi, 1), some s.regs.rdi⟩
  | .ret => ⟨s.rip, instruction.len, some (s.regs.rsp, 8), none⟩
  | _ => ⟨s.rip, instruction.len, none, none⟩

inductive Retires (base returnPC : Val) : Cpu → List Observation → Cpu → Prop where
  | done (s : Cpu) : Retires base returnPC s [] s
  | next {s final : Cpu} {instruction : Instr} {tail : List Observation} :
      s.ms = none → s.rip ≠ returnPC → fetch base s = some instruction →
      Retires base returnPC (step instruction s) tail final →
      Retires base returnPC s (observe s instruction :: tail) final

def readBytes (m : Mem) (src : Val) : Nat → List (BitVec 8)
  | 0 => []
  | n + 1 => m.read src :: readBytes m (src + 1) n

def writeBytes (m : Mem) (dst : Val) : List (BitVec 8) → Mem
  | [] => m
  | b :: bs => writeBytes (m.write dst b) (dst + 1) bs

def copyTrace (base dst src : Val) (n : Nat) : List Observation :=
  (List.range n).map fun i =>
    ⟨base + 3, 2, some (src + BitVec.ofNat 64 i, 1), some (dst + BitVec.ofNat 64 i)⟩

def callTrace (base dst src stack : Val) (n : Nat) : List Observation :=
  [⟨base, 3, none, none⟩] ++ copyTrace base dst src n ++
    [⟨base + 3, 2, none, none⟩, ⟨base + 5, 3, none, none⟩, ⟨base + 8, 1, some (stack, 8), none⟩]

def kept (s : Cpu) : Cpu :=
  { s with
    regs := {s.regs with rax := 0, rcx := 0, rdi := 0, rsi := 0, rsp := 0}
    rip := 0
    mem := Mem.empty }

end Discv5.Copy.X86_64
