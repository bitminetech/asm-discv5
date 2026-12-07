import X86.Semantics
import Models.Discv5LogDistanceImage
import Reference.Discv5LogDistance
import Proofs.Baseline

namespace Discv5.LogDistance.X86_64

open X86 Discv5.Baseline

def wordOperand (r : GPR) : Operand := .mem { base := some r, index := some .rcx }

private def imm32 (a b c d : UInt8) : Operand :=
  .imm ((d.toBitVec ++ c.toBitVec ++ b.toBitVec ++ a.toBitVec).zeroExtend 64)

/-- Restricted long-mode decoder. Opcode, REX, ModRM and SIB bytes select operand forms.
The decoder consumes the immediate and relative bytes directly from the loaded image. -/
def decode : List UInt8 → Option Instr
  | 0xb8 :: a :: b :: c :: d :: _ => some ⟨.mov .d (.reg .rax) (imm32 a b c d), 5⟩
  | 0x31 :: 0xc9 :: _ => some ⟨.bin .xor .d (.reg .rcx) (.reg .rcx), 2⟩
  | 0x48 :: 0x8b :: 0x14 :: 0x0f :: _ => some ⟨.mov .q (.reg .rdx) (wordOperand .rdi), 4⟩
  | 0x48 :: 0x33 :: 0x14 :: 0x0e :: _ => some ⟨.bin .xor .q (.reg .rdx) (wordOperand .rsi), 4⟩
  | 0x48 :: 0x0f :: 0xca :: _ => some ⟨.bswap .q .rdx, 3⟩
  | 0x48 :: 0x85 :: 0xd2 :: _ => some ⟨.bin .test .q (.reg .rdx) (.reg .rdx), 3⟩
  | 0x75 :: disp :: _ => some ⟨.jcc .ne (disp.toBitVec.signExtend 64), 2⟩
  | 0x48 :: 0x83 :: 0xe8 :: imm :: _ =>
    some ⟨.bin .sub .q (.reg .rax) (.imm (imm.toBitVec.signExtend 64)), 4⟩
  | 0x48 :: 0x83 :: 0xc1 :: imm :: _ =>
    some ⟨.bin .add .q (.reg .rcx) (.imm (imm.toBitVec.signExtend 64)), 4⟩
  | 0x48 :: 0x83 :: 0xf9 :: imm :: _ =>
    some ⟨.bin .cmp .q (.reg .rcx) (.imm (imm.toBitVec.signExtend 64)), 4⟩
  | 0x72 :: disp :: _ => some ⟨.jcc .b (disp.toBitVec.signExtend 64), 2⟩
  | 0x31 :: 0xc0 :: _ => some ⟨.bin .xor .d (.reg .rax) (.reg .rax), 2⟩
  | 0xc3 :: _ => some ⟨.ret, 1⟩
  | 0x48 :: 0x0f :: 0xbd :: 0xd2 :: _ => some ⟨.bitcnt .bsr .q .rdx (.reg .rdx), 4⟩
  | 0x48 :: 0x01 :: 0xd0 :: _ => some ⟨.bin .add .q (.reg .rax) (.reg .rdx), 3⟩
  | _ => none

def instructions : List Instr :=
  [⟨.mov .d (.reg .rax) (.imm 256), 5⟩,
   ⟨.bin .xor .d (.reg .rcx) (.reg .rcx), 2⟩,
   ⟨.mov .q (.reg .rdx) (wordOperand .rdi), 4⟩,
   ⟨.bin .xor .q (.reg .rdx) (wordOperand .rsi), 4⟩,
   ⟨.bswap .q .rdx, 3⟩,
   ⟨.bin .test .q (.reg .rdx) (.reg .rdx), 3⟩,
   ⟨.jcc .ne 17, 2⟩,
   ⟨.bin .sub .q (.reg .rax) (.imm 64), 4⟩,
   ⟨.bin .add .q (.reg .rcx) (.imm 8), 4⟩,
   ⟨.bin .cmp .q (.reg .rcx) (.imm 32), 4⟩,
   ⟨.jcc .b (-30), 2⟩,
   ⟨.bin .xor .d (.reg .rax) (.reg .rax), 2⟩,
   ⟨.ret, 1⟩,
   ⟨.bitcnt .bsr .q .rdx (.reg .rdx), 4⟩,
   ⟨.bin .sub .q (.reg .rax) (.imm 63), 4⟩,
   ⟨.bin .add .q (.reg .rax) (.reg .rdx), 3⟩,
   ⟨.ret, 1⟩]

def offsets : List Nat := [0, 5, 7, 11, 15, 18, 21, 23, 27, 31, 35, 37, 39, 40, 44, 48, 51]
def byteImage : List UInt8 := Image.x86_64Bytes.map UInt8.ofBitVec

theorem decoded_image :
    offsets.map (fun offset => decode (byteImage.drop offset)) = instructions.map some := by
  decide +kernel

def memoryImage (base : Address) (memory : Mem) : List UInt8 :=
  (List.range byteImage.length).map (fun i => UInt8.ofBitVec (memory.read (base + BitVec.ofNat 64 i)))

def ImageLoaded (base : Address) (memory : Mem) : Prop := memoryImage base memory = byteImage

def fetch (base : Address) (s : Cpu) : Option Instr :=
  decode ((memoryImage base s.mem).drop ((s.rip - base).toNat))

abbrev Access := Address × Option (Address × Nat)

def observe (i : Instr) (s : Cpu) : Access :=
  (s.rip, match i.op with
    | .mov .q (.reg .rdx) (.mem ea) | .bin .xor .q (.reg .rdx) (.mem ea) =>
      some (ea.addr s (s.rip + BitVec.ofNat 64 i.len), 8)
    | .ret => some (s.regs.rsp, 8)
    | _ => none)

def keptRegs (regs : Regs) : Regs := { regs with rax := 0, rcx := 0, rdx := 0, rsp := 0 }

def protectedState (s : Cpu) : Cpu :=
  { s with regs := keptRegs s.regs, rip := 0, flags := { df := s.flags.df }, oracle := .zero }

inductive Retires (base : Address) : Cpu → List Access → Cpu → Prop where
  | done (s : Cpu) : Retires base s [] s
  | next {s t final : Cpu} {tail : List Access} (i : Instr)
      (live : s.ms = none) (fetched : fetch base s = some i)
      (member : i ∈ instructions) (step : step i s = t)
      (frame : protectedState s = protectedState t)
      (rest : Retires base t tail final) : Retires base s (observe i s :: tail) final

def idWord (memory : Mem) (addr : Address) (index : Nat) : BitVec 64 :=
  Value.bswap .q (memory.readSize .q (addr + BitVec.ofNat 64 (8 * index)))

def readNodeId (memory : Mem) (addr : Address) : NodeId :=
  idWord memory addr 0 ++ (idWord memory addr 1 ++ (idWord memory addr 2 ++ idWord memory addr 3))

def roundWord (memory : Mem) (a b : Address) (index : Nat) : BitVec 64 :=
  idWord memory a index ^^^ idWord memory b index

def wordDistance (word : Nat → BitVec 64) : Nat → Nat → Nat
  | _, 0 => 0
  | i, n + 1 =>
    if word i = 0#64 then wordDistance word (i + 1) n else 64 * n + bitLength (word i)

def code (s : Cpu) : Region := ⟨s.rip, 52⟩
def leftBuffer (s : Cpu) : Region := ⟨s.regs.rdi, 32⟩
def rightBuffer (s : Cpu) : Region := ⟨s.regs.rsi, 32⟩
def stackSlot (s : Cpu) : Region := ⟨s.regs.rsp, 8⟩
def continuation (s : Cpu) : Address := s.mem.readSize .q s.regs.rsp

def scanTrace (base left right : Address) (i : Nat) : List Access :=
  let offset := BitVec.ofNat 64 (8 * i)
  [(base + 7, some (left + offset, 8)), (base + 11, some (right + offset, 8)),
    (base + 15, none), (base + 18, none), (base + 21, none)]

def missTrace (base : Address) : List Access :=
  [(base + 23, none), (base + 27, none), (base + 31, none), (base + 35, none)]

def hitTrace (base stack : Address) : List Access :=
  [(base + 40, none), (base + 44, none), (base + 48, none), (base + 51, some (stack, 8))]

def zeroTrace (base stack : Address) : List Access :=
  [(base + 37, none), (base + 39, some (stack, 8))]

def loopTrace (base left right stack : Address) (word : Nat → BitVec 64) : Nat → Nat → List Access
  | _, 0 => zeroTrace base stack
  | i, n + 1 => scanTrace base left right i ++
    (if word i = 0#64 then missTrace base ++ loopTrace base left right stack word (i + 1) n
      else hitTrace base stack)

def callTrace (s : Cpu) : List Access :=
  (s.rip, none) :: (s.rip + 5, none) ::
    loopTrace s.rip s.regs.rdi s.regs.rsi s.regs.rsp (roundWord s.mem s.regs.rdi s.regs.rsi) 0 4

end Discv5.LogDistance.X86_64
