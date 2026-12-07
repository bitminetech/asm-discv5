import X86.Semantics
import Models.Discv5RLPUIntImage
import Models.Discv5StoreBEX86_64
import Reference.Discv5RLPUInt
import Proofs.Baseline

namespace Discv5.RLPUInt.X86_64

open X86 Discv5.Baseline

def outputOperand : Operand := .mem {base := some .rdi}
private def imm (byte : UInt8) : Address := byte.toBitVec.signExtend 64
private def disp32 (a b c d : UInt8) : Address :=
  (d.toBitVec ++ c.toBitVec ++ b.toBitVec ++ a.toBitVec).signExtend 64

/-- Fixed long-mode opcode and register forms with linked variable immediates. -/
def decode : List UInt8 → Option Instr
  | 0x48 :: 0x85 :: 0xf6 :: _ => some ⟨.bin .test .q (.reg .rsi) (.reg .rsi), 3⟩
  | 0x75 :: d :: _ => some ⟨.jcc .ne (imm d), 2⟩
  | 0xc6 :: 0x07 :: d :: _ => some ⟨.mov .b outputOperand (.imm (d.toBitVec.zeroExtend 64)), 3⟩
  | 0x48 :: 0x8d :: 0x47 :: d :: _ => some ⟨.lea .q .rax {base := some .rdi, disp := imm d}, 4⟩
  | 0xc3 :: _ => some ⟨.ret, 1⟩
  | 0x48 :: 0x81 :: 0xfe :: a :: b :: c :: d :: _ => some ⟨.bin .cmp .q (.reg .rsi) (.imm (disp32 a b c d)), 7⟩
  | 0x73 :: d :: _ => some ⟨.jcc .ae (imm d), 2⟩
  | 0x40 :: 0x88 :: 0x37 :: _ => some ⟨.mov .b outputOperand (.reg .rsi), 3⟩
  | 0x48 :: 0x0f :: 0xbd :: 0xce :: _ => some ⟨.bitcnt .bsr .q .rcx (.reg .rsi), 4⟩
  | 0x4c :: 0x8d :: 0x41 :: d :: _ => some ⟨.lea .q .r8 {base := some .rcx, disp := imm d}, 4⟩
  | 0x49 :: 0xc1 :: 0xe8 :: d :: _ => some ⟨.shift .shr .q (.reg .r8) (.imm8 d.toBitVec), 4⟩
  | 0x41 :: 0x8d :: 0x80 :: a :: b :: c :: d :: _ => some ⟨.lea .d .rax {base := some .r8, disp := disp32 a b c d}, 7⟩
  | 0x88 :: 0x07 :: _ => some ⟨.mov .b outputOperand (.reg .rax), 2⟩
  | 0x48 :: 0xff :: 0xc7 :: _ => some ⟨.un .inc .q (.reg .rdi), 3⟩
  | 0x4a :: 0x8d :: 0x0c :: 0xc5 :: a :: b :: c :: d :: _ => some ⟨.lea .q .rcx {index := some .r8, scale := .s8, disp := disp32 a b c d}, 8⟩
  | 0x48 :: 0x83 :: 0xe9 :: d :: _ => some ⟨.bin .sub .q (.reg .rcx) (.imm (imm d)), 4⟩
  | 0x48 :: 0x89 :: 0xf0 :: _ => some ⟨.mov .q (.reg .rax) (.reg .rsi), 3⟩
  | 0x48 :: 0xd3 :: 0xe8 :: _ => some ⟨.shift .shr .q (.reg .rax) .cl, 3⟩
  | 0x48 :: 0x85 :: 0xc9 :: _ => some ⟨.bin .test .q (.reg .rcx) (.reg .rcx), 3⟩
  | 0x48 :: 0x89 :: 0xf8 :: _ => some ⟨.mov .q (.reg .rax) (.reg .rdi), 3⟩
  | _ => none

def instructions : List Instr :=
  [⟨.bin .test .q (.reg .rsi) (.reg .rsi), 3⟩,
   ⟨.jcc .ne 8, 2⟩,
   ⟨.mov .b outputOperand (.imm 128), 3⟩,
   ⟨.lea .q .rax {base := some .rdi, disp := 1}, 4⟩,
   ⟨.ret, 1⟩,
   ⟨.bin .cmp .q (.reg .rsi) (.imm 128), 7⟩,
   ⟨.jcc .ae 8, 2⟩,
   ⟨.mov .b outputOperand (.reg .rsi), 3⟩,
   ⟨.lea .q .rax {base := some .rdi, disp := 1}, 4⟩,
   ⟨.ret, 1⟩,
   ⟨.bitcnt .bsr .q .rcx (.reg .rsi), 4⟩,
   ⟨.lea .q .r8 {base := some .rcx, disp := 8}, 4⟩,
   ⟨.shift .shr .q (.reg .r8) (.imm8 3), 4⟩,
   ⟨.lea .d .rax {base := some .r8, disp := 128}, 7⟩,
   ⟨.mov .b outputOperand (.reg .rax), 2⟩,
   ⟨.un .inc .q (.reg .rdi), 3⟩,
   ⟨.lea .q .rcx {index := some .r8, scale := .s8}, 8⟩,
   ⟨.bin .sub .q (.reg .rcx) (.imm 8), 4⟩,
   ⟨.mov .q (.reg .rax) (.reg .rsi), 3⟩,
   ⟨.shift .shr .q (.reg .rax) .cl, 3⟩,
   ⟨.mov .b outputOperand (.reg .rax), 2⟩,
   ⟨.un .inc .q (.reg .rdi), 3⟩,
   ⟨.bin .test .q (.reg .rcx) (.reg .rcx), 3⟩,
   ⟨.jcc .ne (-20), 2⟩,
   ⟨.mov .q (.reg .rax) (.reg .rdi), 3⟩,
   ⟨.ret, 1⟩]

def offsets : List Nat := [0, 3, 5, 8, 12, 13, 20, 22, 25, 29, 30, 34, 38, 42, 49, 51, 54, 62, 66, 69, 72, 74, 77, 80, 82, 85]

def byteImage : List UInt8 := Image.x86_64Bytes.map UInt8.ofBitVec

theorem decoded_image :
    offsets.map (fun offset => decode (byteImage.drop offset)) = instructions.map some := by
  decide +kernel

def memoryImage (base : Address) (memory : Mem) : List UInt8 :=
  (List.range byteImage.length).map (fun i => UInt8.ofBitVec (memory.read (base + BitVec.ofNat 64 i)))

def ImageLoaded (base : Address) (memory : Mem) : Prop := memoryImage base memory = byteImage

def fetch (base : Address) (s : Cpu) : Option Instr :=
  decode ((memoryImage base s.mem).drop ((s.rip - base).toNat))

structure Access where
  ip : Address
  width : Nat
  read : Option Address
  write : Option (Address × BitVec 8)
  deriving DecidableEq

def observe (i : Instr) (s : Cpu) : Access :=
  match i.op with
  | .mov .b (.mem ea) (.reg r _) =>
    ⟨s.rip, i.len, none, some (ea.addr s (s.rip + BitVec.ofNat 64 i.len), (s.regs.get r).setWidth 8)⟩
  | .mov .b (.mem ea) (.imm val) =>
    ⟨s.rip, i.len, none, some (ea.addr s (s.rip + BitVec.ofNat 64 i.len), val.setWidth 8)⟩
  | .ret => ⟨s.rip, i.len, some s.regs.rsp, none⟩
  | _ => ⟨s.rip, i.len, none, none⟩

def keptRegs (regs : Regs) : Regs :=
  { regs with rax := 0, rcx := 0, rdx := 0, rdi := 0, r8 := 0, rsp := 0 }

def protectedState (s : Cpu) : Cpu :=
  { s with regs := keptRegs s.regs, rip := 0, flags := {df := s.flags.df}, oracle := .zero, mem := {} }

abbrev writeBytes := Discv5.StoreBE.X86_64.writeBytes

def applyWrite (m : Mem) (ev : Access) : Mem :=
  match ev.write with
  | none => m
  | some (a, byte) => m.write a byte

inductive Retires (base : Address) : Cpu → List Access → Cpu → Prop where
  | done (s : Cpu) : Retires base s [] s
  | next {s t final : Cpu} {tail : List Access} (i : Instr)
      (live : s.ms = none) (fetched : fetch base s = some i) (member : i ∈ instructions)
      (step : step i s = t) (frame : protectedState s = protectedState t)
      (memory : t.mem = applyWrite s.mem (observe i s)) (rest : Retires base t tail final) :
    Retires base s (observe i s :: tail) final

def result (s : Cpu) : List (BitVec 8) := reference s.regs.rsi

def output (s : Cpu) : Region := ⟨s.regs.rdi, (result s).length⟩
def code (s : Cpu) : Region := ⟨s.rip, 86⟩
def returnSlot (s : Cpu) : Region := ⟨s.regs.rsp, 8⟩
def continuation (s : Cpu) : Address := s.mem.readSize .q s.regs.rsp

def plain (base : Address) (off width : Nat) : Access := ⟨base + BitVec.ofNat 64 off, width, none, none⟩
def written (base : Address) (off width : Nat) (p : Address) (byte : BitVec 8) : Access :=
  ⟨base + BitVec.ofNat 64 off, width, none, some (p, byte)⟩
def returned (base : Address) (off : Nat) (stack : Address) : Access :=
  ⟨base + BitVec.ofNat 64 off, 1, some stack, none⟩

def loopTrace (base stack : Address) (value : BitVec 64) : Nat → Address → List Access
  | 0, _ => [plain base 82 3, returned base 85 stack]
  | n + 1, p =>
    [plain base 62 4, plain base 66 3, plain base 69 3,
      written base 72 2 p (Discv5.StoreBE.byteAt value n), plain base 74 3, plain base 77 3,
      plain base 80 2] ++ loopTrace base stack value n (p + 1#64)

def callTrace (s : Cpu) : List Access :=
  let base := s.rip
  let value := s.regs.rsi
  let p := s.regs.rdi
  let byte := prefixByte value
  [plain base 0 3, plain base 3 2] ++
    if value = 0#64 then
      [written base 5 3 p byte, plain base 8 4, returned base 12 s.regs.rsp]
    else if value.toNat < 128 then
      [plain base 13 7, plain base 20 2, written base 22 3 p byte, plain base 25 4,
        returned base 29 s.regs.rsp]
    else
      [plain base 13 7, plain base 20 2, plain base 30 4, plain base 34 4, plain base 38 4,
        plain base 42 7, written base 49 2 p byte, plain base 51 3, plain base 54 8] ++
        loopTrace base s.regs.rsp value (lengthBytes value) (p + 1#64)

end Discv5.RLPUInt.X86_64
