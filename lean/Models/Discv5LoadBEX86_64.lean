import X86.Semantics
import Models.Discv5LoadBEImage

namespace Discv5.LoadBE.X86_64

open X86

/-- Restricted decoder for the long-mode instruction forms used in this symbol.
Fixed prefixes and ModRM bytes select registers. Variable immediate and displacement
bytes are read from the supplied machine bytes. -/
def decode : List UInt8 → Option Instr
  | 0x31 :: 0xc0 :: _ => some ⟨.bin .xor .d (.reg .rax) (.reg .rax), 2⟩
  | 0x48 :: 0x85 :: 0xf6 :: _ => some ⟨.bin .test .q (.reg .rsi) (.reg .rsi), 3⟩
  | 0x74 :: distance :: _ => some ⟨.jcc .e (distance.toBitVec.signExtend 64), 2⟩
  | 0x48 :: 0xc1 :: 0xe0 :: amount :: _ => some ⟨.shift .shl .q (.reg .rax) (.imm8 amount.toBitVec), 4⟩
  | 0x0f :: 0xb6 :: 0x0f :: _ => some ⟨.movx .zero .d .b .rcx (.mem { base := some .rdi }), 3⟩
  | 0x48 :: 0x09 :: 0xc8 :: _ => some ⟨.bin .or .q (.reg .rax) (.reg .rcx), 3⟩
  | 0x48 :: 0xff :: 0xc7 :: _ => some ⟨.un .inc .q (.reg .rdi), 3⟩
  | 0x48 :: 0xff :: 0xce :: _ => some ⟨.un .dec .q (.reg .rsi), 3⟩
  | 0xeb :: distance :: _ => some ⟨.jmp (.rel (distance.toBitVec.signExtend 64)), 2⟩
  | 0xc3 :: _ => some ⟨.ret, 1⟩
  | _ => none

def clear : Instr := ⟨.bin .xor .d (.reg .rax) (.reg .rax), 2⟩
def test : Instr := ⟨.bin .test .q (.reg .rsi) (.reg .rsi), 3⟩
def branch : Instr := ⟨.jcc .e 18, 2⟩
def shiftByte : Instr := ⟨.shift .shl .q (.reg .rax) (.imm8 8), 4⟩
def loadByte : Instr := ⟨.movx .zero .d .b .rcx (.mem { base := some .rdi }), 3⟩
def combine : Instr := ⟨.bin .or .q (.reg .rax) (.reg .rcx), 3⟩
def advancePointer : Instr := ⟨.un .inc .q (.reg .rdi), 3⟩
def decreaseCount : Instr := ⟨.un .dec .q (.reg .rsi), 3⟩
def again : Instr := ⟨.jmp (.rel (-23)), 2⟩
def ret : Instr := ⟨.ret, 1⟩

def instructions : List Instr :=
  [clear, test, branch, shiftByte, loadByte, combine, advancePointer, decreaseCount, again, ret]

def offsets : List Nat := [0, 2, 5, 7, 11, 14, 17, 20, 23, 25]

def byteImage : List UInt8 := Image.x86_64Bytes.map UInt8.ofBitVec

theorem image_decode :
    offsets.map (fun offset => decode (byteImage.drop offset)) = instructions.map some := by
  decide +kernel

def memoryImage (base : Val) (memory : Mem) : List UInt8 :=
  (List.range byteImage.length).map (fun i => UInt8.ofBitVec (memory.read (base + BitVec.ofNat 64 i)))

def ImageLoaded (base : Val) (memory : Mem) : Prop := memoryImage base memory = byteImage

/-- Select and decode the suffix at the current IP from a snapshot of the linked symbol's
mapped byte extent. The decoder consumes only the leading instruction. -/
def fetch (base : Val) (s : Cpu) : Option Instr :=
  decode ((memoryImage base s.mem).drop ((s.rip - base).toNat))

/-- Excludes the integer registers, RIP, arithmetic flags and model oracle.
In particular, memory, DF, vector state, segment bases and stop status remain visible. -/
def protectedState (s : Cpu) : Cpu :=
  { s with regs := {}, rip := 0, flags := { df := s.flags.df }, oracle := .zero }

/-- Instruction fetch address and any data-read address and width in bytes. -/
abbrev Access := Val × Option (Val × Nat)

def observe (i : Instr) (s : Cpu) : Access :=
  (s.rip, match i.op with
    | .movx _ _ width _ (.mem ea) => some (ea.addr s (s.rip + BitVec.ofNat 64 i.len), width.bytes)
    | .ret => some (s.regs.rsp, 8)
    | _ => none)

inductive Retires (base : Val) : Cpu → List Access → Cpu → Prop where
  | done (state : Cpu) : Retires base state [] state
  | next {s final : Cpu} {tail : List Access} (i : Instr)
      (live : s.ms = none) (fetched : fetch base s = some i) (member : i ∈ instructions)
      (memory : (step i s).mem = s.mem) (rest : Retires base (step i s) tail final) :
      Retires base s (observe i s :: tail) final

def roundTrace (base pointer : Val) : List Access :=
  [(base + 2, none), (base + 5, none), (base + 7, none), (base + 11, some (pointer, 1)),
   (base + 14, none), (base + 17, none), (base + 20, none), (base + 23, none)]

def returnTrace (base stack : Val) : List Access :=
  [(base + 2, none), (base + 5, none), (base + 25, some (stack, 8))]

def loopTrace (base pointer stack : Val) : Nat → List Access
  | 0 => returnTrace base stack
  | n + 1 => roundTrace base pointer ++ loopTrace base (pointer + 1) stack n

/-- Architectural observations of a call for its public pointer, length, stack and code base. -/
def callTrace (base pointer stack : Val) (n : Nat) : List Access :=
  (base, none) :: loopTrace base pointer stack n

def inputBytes (memory : Mem) (pointer : Val) : Nat → List UInt8
  | 0 => []
  | n + 1 => UInt8.ofBitVec (memory.read pointer) :: inputBytes memory (pointer + 1) n

def lastByte (previous : Val) : List UInt8 → Val
  | [] => previous
  | head :: tail => lastByte (head.toBitVec.zeroExtend 64) tail

structure ScratchResult (before after : Cpu) (n : Nat) (bytes : List UInt8) : Prop where
  count : after.regs.rsi = 0#64
  pointer : after.regs.rdi = before.regs.rdi + BitVec.ofNat 64 n
  octet : after.regs.rcx = lastByte before.regs.rcx bytes

/-- Projects all GPRs except the four scratch registers and RSP, which is checked separately. -/
def keptRegs (regs : Regs) : Regs :=
  { regs with rax := 0, rcx := 0, rdi := 0, rsi := 0, rsp := 0 }

structure Returns (before after : Cpu) : Prop where
  address : after.rip = before.mem.readSize .q before.regs.rsp
  stack : after.regs.rsp = before.regs.rsp + 8
  registers : keptRegs after.regs = keptRegs before.regs
  ambient : protectedState after = protectedState before
  definedFlags : { after.flags with af := false } = { pf := true, zf := true, df := before.flags.df }

end Discv5.LoadBE.X86_64
