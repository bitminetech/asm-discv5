import X86.Semantics

namespace Discv5.Zero.X86_64

open X86

def image : List UInt8 := [0x48, 0x89, 0xf1, 0x31, 0xc0, 0xf3, 0xaa, 0x48, 0x89, 0xf8, 0xc3]

def loadCounter : Instr := ⟨.mov .q (.reg .rcx) (.reg .rsi), 3⟩
def clear : Instr := ⟨.bin .xor .d (.reg .rax) (.reg .rax), 2⟩
def zeroBytes : Instr := ⟨.repstrop .rep .stos .b, 2⟩
def setResult : Instr := ⟨.mov .q (.reg .rax) (.reg .rdi), 3⟩
def ret : Instr := ⟨.ret, 1⟩

/-- The long-mode instruction forms in this entry. -/
def decode : List UInt8 → Option Instr
  | 0x48 :: 0x89 :: 0xf1 :: _ => some loadCounter
  | 0x31 :: 0xc0 :: _ => some clear
  | 0xf3 :: 0xaa :: _ => some zeroBytes
  | 0x48 :: 0x89 :: 0xf8 :: _ => some setResult
  | 0xc3 :: _ => some ret
  | _ => none

def offsets : List Nat := [0, 3, 5, 7, 10]
def instructions : List Instr := [loadCounter, clear, zeroBytes, setResult, ret]

def memoryImage (base : Val) (memory : Mem) : List UInt8 :=
  (List.range image.length).map fun i => UInt8.ofBitVec (memory.read (base + BitVec.ofNat 64 i))

def ImageLoaded (base : Val) (memory : Mem) : Prop :=
  memoryImage base memory = image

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
  | .repstrop .rep .stos .b =>
    ⟨s.rip, instruction.len, none, if s.regs.rcx = 0 then none else some s.regs.rdi⟩
  | .ret => ⟨s.rip, instruction.len, some (s.regs.rsp, 8), none⟩
  | _ => ⟨s.rip, instruction.len, none, none⟩

inductive Retires (base returnPC : Val) : Cpu → List Observation → Cpu → Prop where
  | done (s : Cpu) : Retires base returnPC s [] s
  | next {s final : Cpu} {instruction : Instr} {tail : List Observation} :
      s.ms = none → s.rip ≠ returnPC → fetch base s = some instruction →
      Retires base returnPC (step instruction s) tail final →
      Retires base returnPC s (observe s instruction :: tail) final

def fill (memory : Mem) (dst : Val) : Nat → Mem
  | 0 => memory
  | n + 1 => fill (memory.write dst 0) (dst + 1) n

def writeTrace (base dst : Val) (n : Nat) : List Observation :=
  (List.range n).map (fun i => ⟨base + 5, 2, none, some (dst + BitVec.ofNat 64 i)⟩)

def callTrace (base dst stack : Val) (n : Nat) : List Observation :=
  [⟨base, 3, none, none⟩, ⟨base + 3, 2, none, none⟩] ++
    writeTrace base dst n ++
    [⟨base + 5, 2, none, none⟩, ⟨base + 7, 3, none, none⟩, ⟨base + 10, 1, some (stack, 8), none⟩]

/-- Architectural state retained across the core ABI call. Its volatile
arithmetic flags and undefined-flag oracle cursor can change. -/
def kept (s : Cpu) : Cpu :=
  let flags : Flags := default
  {s with
    regs := {s.regs with rax := 0, rcx := 0, rdi := 0, rsp := 0}
    rip := 0
    mem := Mem.empty
    flags := {flags with df := s.flags.df}
    oracle := {s.oracle with cursor := 0}}

end Discv5.Zero.X86_64
