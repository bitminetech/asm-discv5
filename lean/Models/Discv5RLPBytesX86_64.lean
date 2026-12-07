import X86.Semantics
import Models.Discv5RLPBytesImage
import Models.Discv5StoreBEX86_64
import Reference.Discv5RLPBytes
import Proofs.Baseline
import Models.Discv5CopyX86_64

namespace Discv5.RLPBytes.X86_64

open X86 Discv5.Baseline

def outputOperand : Operand := .mem {base := some .rdi}
private def imm (byte : UInt8) : Address := byte.toBitVec.signExtend 64
private def disp32 (a b c d : UInt8) : Address :=
  (d.toBitVec ++ c.toBitVec ++ b.toBitVec ++ a.toBitVec).signExtend 64

/-- Fixed long-mode opcode and register forms with linked variable immediates. -/
def decode : List UInt8 → Option Instr
  | 0x48 :: 0x83 :: 0xfa :: d :: _ => some ⟨.bin .cmp .q (.reg .rdx) (.imm (imm d)), 4⟩
  | 0x75 :: d :: _ => some ⟨.jcc .ne (imm d), 2⟩
  | 0x0f :: 0xb6 :: 0x06 :: _ => some ⟨.movx .zero .d .b .rax (.mem {base := some .rsi}), 3⟩
  | 0x3d :: a :: b :: c :: d :: _ => some ⟨.bin .cmp .d (.reg .rax) (.imm (disp32 a b c d)), 5⟩
  | 0x73 :: d :: _ => some ⟨.jcc .ae (imm d), 2⟩
  | 0x48 :: 0x8d :: 0x47 :: d :: _ => some ⟨.lea .q .rax {base := some .rdi, disp := imm d}, 4⟩
  | 0xc3 :: _ => some ⟨.ret, 1⟩
  | 0x49 :: 0x89 :: 0xf1 :: _ => some ⟨.mov .q (.reg .r9) (.reg .rsi), 3⟩
  | 0x77 :: d :: _ => some ⟨.jcc .a (imm d), 2⟩
  | 0x8d :: 0x82 :: a :: b :: c :: d :: _ => some ⟨.lea .d .rax {base := some .rdx, disp := disp32 a b c d}, 6⟩
  | 0xeb :: d :: _ => some ⟨.jmp (.rel (imm d)), 2⟩
  | 0x48 :: 0x0f :: 0xbd :: 0xca :: _ => some ⟨.bitcnt .bsr .q .rcx (.reg .rdx), 4⟩
  | 0x4c :: 0x8d :: 0x41 :: d :: _ => some ⟨.lea .q .r8 {base := some .rcx, disp := imm d}, 4⟩
  | 0x49 :: 0xc1 :: 0xe8 :: d :: _ => some ⟨.shift .shr .q (.reg .r8) (.imm8 d.toBitVec), 4⟩
  | 0x41 :: 0x8d :: 0x80 :: a :: b :: c :: d :: _ => some ⟨.lea .d .rax {base := some .r8, disp := disp32 a b c d}, 7⟩
  | 0x88 :: 0x07 :: _ => some ⟨.mov .b outputOperand (.reg .rax), 2⟩
  | 0x48 :: 0xff :: 0xc7 :: _ => some ⟨.un .inc .q (.reg .rdi), 3⟩
  | 0x4a :: 0x8d :: 0x0c :: 0xc5 :: a :: b :: c :: d :: _ => some ⟨.lea .q .rcx {index := some .r8, scale := .s8, disp := disp32 a b c d}, 8⟩
  | 0x48 :: 0x83 :: 0xe9 :: d :: _ => some ⟨.bin .sub .q (.reg .rcx) (.imm (imm d)), 4⟩
  | 0x48 :: 0x89 :: 0xd0 :: _ => some ⟨.mov .q (.reg .rax) (.reg .rdx), 3⟩
  | 0x48 :: 0xd3 :: 0xe8 :: _ => some ⟨.shift .shr .q (.reg .rax) .cl, 3⟩
  | 0x48 :: 0x85 :: 0xc9 :: _ => some ⟨.bin .test .q (.reg .rcx) (.reg .rcx), 3⟩
  | 0x48 :: 0x89 :: 0xf8 :: _ => some ⟨.mov .q (.reg .rax) (.reg .rdi), 3⟩
  | 0x4c :: 0x89 :: 0xce :: _ => some ⟨.mov .q (.reg .rsi) (.reg .r9), 3⟩
  | 0x48 :: 0x89 :: 0xd1 :: _ => some Discv5.Copy.X86_64.loadCounter
  | 0xf3 :: 0xa4 :: _ => some Discv5.Copy.X86_64.copyBytes
  | _ => none

def instructions : List Instr :=
  [⟨.bin .cmp .q (.reg .rdx) (.imm 1), 4⟩,
   ⟨.jcc .ne 17, 2⟩,
   ⟨.movx .zero .d .b .rax (.mem {base := some .rsi}), 3⟩,
   ⟨.bin .cmp .d (.reg .rax) (.imm 128), 5⟩,
   ⟨.jcc .ae 7, 2⟩,
   ⟨.mov .b outputOperand (.reg .rax), 2⟩,
   ⟨.lea .q .rax {base := some .rdi, disp := 1}, 4⟩,
   ⟨.ret, 1⟩,
   ⟨.mov .q (.reg .r9) (.reg .rsi), 3⟩,
   ⟨.bin .cmp .q (.reg .rdx) (.imm 55), 4⟩,
   ⟨.jcc .a 13, 2⟩,
   ⟨.lea .d .rax {base := some .rdx, disp := 128}, 6⟩,
   ⟨.mov .b outputOperand (.reg .rax), 2⟩,
   ⟨.un .inc .q (.reg .rdi), 3⟩,
   ⟨.jmp (.rel 52), 2⟩,
   ⟨.bitcnt .bsr .q .rcx (.reg .rdx), 4⟩,
   ⟨.lea .q .r8 {base := some .rcx, disp := 8}, 4⟩,
   ⟨.shift .shr .q (.reg .r8) (.imm8 3), 4⟩,
   ⟨.lea .d .rax {base := some .r8, disp := 183}, 7⟩,
   ⟨.mov .b outputOperand (.reg .rax), 2⟩,
   ⟨.un .inc .q (.reg .rdi), 3⟩,
   ⟨.lea .q .rcx {index := some .r8, scale := .s8}, 8⟩,
   ⟨.bin .sub .q (.reg .rcx) (.imm 8), 4⟩,
   ⟨.mov .q (.reg .rax) (.reg .rdx), 3⟩,
   ⟨.shift .shr .q (.reg .rax) .cl, 3⟩,
   ⟨.mov .b outputOperand (.reg .rax), 2⟩,
   ⟨.un .inc .q (.reg .rdi), 3⟩,
   ⟨.bin .test .q (.reg .rcx) (.reg .rcx), 3⟩,
   ⟨.jcc .ne (-20), 2⟩,
   ⟨.mov .q (.reg .rsi) (.reg .r9), 3⟩,
   Discv5.Copy.X86_64.loadCounter,
   Discv5.Copy.X86_64.copyBytes,
   ⟨.mov .q (.reg .rax) (.reg .rdi), 3⟩,
   ⟨.ret, 1⟩]

def offsets : List Nat :=
  [0,4,6,9,14,16,18,22,23,26,30,32,38,40,43,45,49,53,57,64,66,69,77,81,84,87,89,92,95,97,100,103,105,108]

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
  read : Option (Address × Nat)
  write : Option (Address × BitVec 8)
  deriving DecidableEq

def observe (i : Instr) (s : Cpu) : Access :=
  match i.op with
  | .mov .b (.mem ea) (.reg r _) =>
    ⟨s.rip, i.len, none, some (ea.addr s (s.rip + BitVec.ofNat 64 i.len), (s.regs.get r).setWidth 8)⟩
  | .mov .b (.mem ea) (.imm val) =>
    ⟨s.rip, i.len, none, some (ea.addr s (s.rip + BitVec.ofNat 64 i.len), val.setWidth 8)⟩
  | .movx .zero .d .b .rax (.mem ea) =>
    ⟨s.rip, i.len, some (ea.addr s (s.rip + BitVec.ofNat 64 i.len), 1), none⟩
  | .repstrop .rep .movs .b =>
    if s.regs.rcx = 0#64 then ⟨s.rip, i.len, none, none⟩
    else ⟨s.rip, i.len, some (s.regs.rsi, 1), some (s.regs.rdi, s.mem.read s.regs.rsi)⟩
  | .ret => ⟨s.rip, i.len, some (s.regs.rsp, 8), none⟩
  | _ => ⟨s.rip, i.len, none, none⟩

def keptRegs (regs : Regs) : Regs :=
  { regs with rax := 0, rcx := 0, rdi := 0, rsi := 0, r8 := 0, r9 := 0, rsp := 0 }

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

abbrev length (s : Cpu) : Address := s.regs.rdx
abbrev dst (s : Cpu) : Address := s.regs.rdi
abbrev src (s : Cpu) : Address := s.regs.rsi
abbrev readBytes := Discv5.Copy.X86_64.readBytes
def dataBytes (s : Cpu) : List (BitVec 8) := readBytes s.mem (src s) (length s).toNat
def result (s : Cpu) : List (BitVec 8) := reference (dataBytes s)
def input (s : Cpu) : Region := ⟨src s, (length s).toNat⟩

def output (s : Cpu) : Region := ⟨s.regs.rdi, (result s).length⟩
def code (s : Cpu) : Region := ⟨s.rip, 109⟩
def returnSlot (s : Cpu) : Region := ⟨s.regs.rsp, 8⟩
def continuation (s : Cpu) : Address := s.mem.readSize .q s.regs.rsp

def plain (base : Address) (off width : Nat) : Access := ⟨base + BitVec.ofNat 64 off, width, none, none⟩
def written (base : Address) (off width : Nat) (p : Address) (byte : BitVec 8) : Access :=
  ⟨base + BitVec.ofNat 64 off, width, none, some (p, byte)⟩
def returned (base : Address) (off : Nat) (stack : Address) : Access :=
  ⟨base + BitVec.ofNat 64 off, 1, some (stack, 8), none⟩

def loopTrace (base : Address) (value : BitVec 64) : Nat → Address → List Access
  | 0, _ => []
  | n + 1, p =>
    [plain base 77 4, plain base 81 3, plain base 84 3,
      written base 87 2 p (Discv5.StoreBE.byteAt value n), plain base 89 3, plain base 92 3,
      plain base 95 2] ++ loopTrace base value n (p + 1#64)

def copyTrace (base dst src stack : Address) : List (BitVec 8) → List Access
  | [] => [plain base 103 2, plain base 105 3, returned base 108 stack]
  | byte :: tail =>
    ⟨base + 103#64, 2, some (src, 1), some (dst, byte)⟩ ::
      copyTrace base (dst + 1#64) (src + 1#64) stack tail

def readLiteral (base source : Address) : Access := ⟨base + 6#64, 3, some (source, 1), none⟩

def headerTrace (base p : Address) (value : BitVec 64) : List Access :=
  let mark := Discv5.RLPHeader.prefixByte value 0x80#64
  if value.toNat ≤ 55 then [plain base 32 6, written base 38 2 p mark, plain base 40 3, plain base 43 2]
  else
    [plain base 45 4, plain base 49 4, plain base 53 4, plain base 57 7, written base 64 2 p mark,
      plain base 66 3, plain base 69 8] ++ loopTrace base value (lengthBytes value) (p + 1#64)

def literal (s : Cpu) : Prop := length s = 1#64 ∧ (s.mem.read (src s)).toNat < 128

def callTrace (s : Cpu) : List Access :=
  let b := s.rip
  let n := length s
  let byte := s.mem.read (src s)
  [plain b 0 4, plain b 4 2] ++
    (if n = 1#64 then [readLiteral b (src s), plain b 9 5, plain b 14 2] else []) ++
    if n = 1#64 ∧ byte.toNat < 128 then
      [written b 16 2 (dst s) byte, plain b 18 4, returned b 22 s.regs.rsp]
    else
      [plain b 23 3, plain b 26 4, plain b 30 2] ++ headerTrace b (dst s) n ++
      [plain b 97 3, plain b 100 3] ++
      copyTrace b (dst s + BitVec.ofNat 64 (header n).length) (src s) s.regs.rsp (dataBytes s)

end Discv5.RLPBytes.X86_64
