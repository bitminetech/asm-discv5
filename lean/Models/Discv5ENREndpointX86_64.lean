import X86.Semantics
import Models.Discv5ENREndpointImage
import Reference.Discv5ENREndpoint

namespace Discv5.ENREndpoint.X86_64

open X86

private def memoryOperand (r : GPR) (disp : UInt8 := 0) : Operand :=
  .mem {base := some r, disp := disp.toBitVec.signExtend 64}

private def immediate32 (a b c d : UInt8) : BitVec 32 :=
  d.toBitVec ++ c.toBitVec ++ b.toBitVec ++ a.toBitVec

def decode : List UInt8 → Option Instr
  | 0x31 :: 0xc0 :: _ => some ⟨.bin .xor .d (.reg .rax) (.reg .rax), 2⟩
  | 0x48 :: 0x89 :: 0x06 :: _ => some ⟨.mov .q (memoryOperand .rsi) (.reg .rax), 3⟩
  | 0x48 :: 0x89 :: 0x46 :: d :: _ => some ⟨.mov .q (memoryOperand .rsi d) (.reg .rax), 4⟩
  | 0x48 :: 0x8b :: 0x4f :: d :: _ => some ⟨.mov .q (.reg .rcx) (memoryOperand .rdi d), 4⟩
  | 0x89 :: 0xca :: _ => some ⟨.mov .d (.reg .rdx) (.reg .rcx), 2⟩
  | 0x83 :: 0xe2 :: n :: _ => some ⟨.bin .and .d (.reg .rdx) (.imm (n.toBitVec.signExtend 64)), 3⟩
  | 0x83 :: 0xfa :: n :: _ => some ⟨.bin .cmp .d (.reg .rdx) (.imm (n.toBitVec.signExtend 64)), 3⟩
  | 0x75 :: d :: _ => some ⟨.jcc .ne (d.toBitVec.signExtend 64), 2⟩
  | 0x48 :: 0x8b :: 0x57 :: d :: _ => some ⟨.mov .q (.reg .rdx) (memoryOperand .rdi d), 4⟩
  | 0x48 :: 0x85 :: 0xd2 :: _ => some ⟨.bin .test .q (.reg .rdx) (.reg .rdx), 3⟩
  | 0x74 :: d :: _ => some ⟨.jcc .e (d.toBitVec.signExtend 64), 2⟩
  | 0x48 :: 0x89 :: 0x16 :: _ => some ⟨.mov .q (memoryOperand .rsi) (.reg .rdx), 3⟩
  | 0x48 :: 0xc7 :: 0x46 :: d :: n0 :: n1 :: n2 :: n3 :: _ =>
    some ⟨.mov .q (memoryOperand .rsi d) (.imm ((immediate32 n0 n1 n2 n3).signExtend 64)), 8⟩
  | 0x8b :: 0x57 :: d :: _ => some ⟨.mov .d (.reg .rdx) (memoryOperand .rdi d), 3⟩
  | 0x89 :: 0x56 :: d :: _ => some ⟨.mov .d (memoryOperand .rsi d) (.reg .rdx), 3⟩
  | 0x48 :: 0x89 :: 0x56 :: d :: _ => some ⟨.mov .q (memoryOperand .rsi d) (.reg .rdx), 4⟩
  | 0xb8 :: n0 :: n1 :: n2 :: n3 :: _ => some ⟨.mov .d (.reg .rax)
        (.imm ((immediate32 n0 n1 n2 n3).zeroExtend 64)), 5⟩
  | 0xf6 :: 0xc1 :: n :: _ => some ⟨.bin .test .b (.reg .rcx) (.imm (n.toBitVec.zeroExtend 64)), 3⟩
  | 0xeb :: d :: _ => some ⟨.jmp (.rel (d.toBitVec.signExtend 64)), 2⟩
  | 0xc3 :: _ => some ⟨.ret, 1⟩
  | _ => none

def instructions : List Instr :=
  [⟨.bin .xor .d (.reg .rax) (.reg .rax), 2⟩,
   ⟨.mov .q (.mem {base := some .rsi, disp := 0}) (.reg .rax), 3⟩,
   ⟨.mov .q (.mem {base := some .rsi, disp := 8}) (.reg .rax), 4⟩,
   ⟨.mov .q (.mem {base := some .rsi, disp := 16}) (.reg .rax), 4⟩,
   ⟨.mov .q (.mem {base := some .rsi, disp := 24}) (.reg .rax), 4⟩,
   ⟨.mov .q (.reg .rcx) (.mem {base := some .rdi, disp := 120}), 4⟩,
   ⟨.mov .d (.reg .rdx) (.reg .rcx), 2⟩,
   ⟨.bin .and .d (.reg .rdx) (.imm 3), 3⟩,
   ⟨.bin .cmp .d (.reg .rdx) (.imm 3), 3⟩,
   ⟨.jcc .ne 32, 2⟩,
   ⟨.mov .q (.reg .rdx) (.mem {base := some .rdi, disp := 88}), 4⟩,
   ⟨.bin .test .q (.reg .rdx) (.reg .rdx), 3⟩,
   ⟨.jcc .e 23, 2⟩,
   ⟨.mov .q (.mem {base := some .rsi, disp := 0}) (.reg .rdx), 3⟩,
   ⟨.mov .q (.mem {base := some .rsi, disp := 8}) (.imm 4), 8⟩,
   ⟨.mov .d (.reg .rdx) (.mem {base := some .rdi, disp := 80}), 3⟩,
   ⟨.mov .d (.mem {base := some .rsi, disp := 16}) (.reg .rdx), 3⟩,
   ⟨.mov .d (.reg .rax) (.imm 1), 5⟩,
   ⟨.ret, 1⟩,
   ⟨.bin .test .b (.reg .rcx) (.imm 4), 3⟩,
   ⟨.jcc .e 58, 2⟩,
   ⟨.bin .test .b (.reg .rcx) (.imm 8), 3⟩,
   ⟨.jcc .ne 11, 2⟩,
   ⟨.bin .test .b (.reg .rcx) (.imm 2), 3⟩,
   ⟨.jcc .e 48, 2⟩,
   ⟨.mov .q (.reg .rdx) (.mem {base := some .rdi, disp := 88}), 4⟩,
   ⟨.jmp (.rel 4), 2⟩,
   ⟨.mov .q (.reg .rdx) (.mem {base := some .rdi, disp := 112}), 4⟩,
   ⟨.bin .test .q (.reg .rdx) (.reg .rdx), 3⟩,
   ⟨.jcc .e 33, 2⟩,
   ⟨.mov .q (.mem {base := some .rsi, disp := 0}) (.reg .rdx), 3⟩,
   ⟨.mov .q (.mem {base := some .rsi, disp := 8}) (.imm 6), 8⟩,
   ⟨.mov .q (.reg .rdx) (.mem {base := some .rdi, disp := 96}), 4⟩,
   ⟨.mov .q (.mem {base := some .rsi, disp := 16}) (.reg .rdx), 4⟩,
   ⟨.mov .q (.reg .rdx) (.mem {base := some .rdi, disp := 104}), 4⟩,
   ⟨.mov .q (.mem {base := some .rsi, disp := 24}) (.reg .rdx), 4⟩,
   ⟨.mov .d (.reg .rax) (.imm 1), 5⟩,
   ⟨.ret, 1⟩,
   ⟨.ret, 1⟩]

def offsets : List Nat :=
  [0, 2, 5, 9, 13, 17, 21, 23, 26, 29, 31, 35, 38, 40, 43, 51, 54, 57, 62, 63, 66, 68, 71, 73, 76, 78, 82, 84, 88, 91, 93, 96, 104, 108, 112, 116, 120, 125, 126]

abbrev Site := Fin 39

def instructionAt (i : Site) : Instr := instructions[i.val]'(by exact i.isLt)
def sitePC (base : Val) (i : Site) : Val := base + BitVec.ofNat 64 offsets[i.val]!

def memoryImage (base : Val) (mem : Mem) : List UInt8 :=
  (List.range Image.x86_64.length).map fun i => UInt8.ofBitVec (mem.read (base + BitVec.ofNat 64 i))

def ImageLoaded (base : Val) (mem : Mem) : Prop := memoryImage base mem = Image.x86_64

def fetch (base : Val) (s : Cpu) : Option Instr :=
  let offset := (s.rip - base).toNat
  if offset ∈ offsets then decode ((memoryImage base s.mem).drop offset) else none

def continuation (s : Cpu) : Val := s.mem.readSize .q s.regs.rsp

def fields (m : Mem) (p : Val) : RecordFields :=
  ⟨m.readSize .q (p + 120#64), (m.readSize .d (p + 80#64)).setWidth 32, m.readSize .q (p + 88#64),
    m.readSize .q (p + 96#64), m.readSize .q (p + 104#64), m.readSize .q (p + 112#64)⟩

structure Observation where
  pc : Val
  width : Nat
  read : Option (Val × Nat)
  write : Option (Val × Nat)

def observe (s : Cpu) (i : Instr) : Observation :=
  let next := s.rip + BitVec.ofNat 64 i.len
  match i.op with
  | .mov width (.reg _) (.mem ea) => ⟨s.rip, i.len, some (ea.addr s next, width.bytes), none⟩
  | .mov width (.mem ea) _ => ⟨s.rip, i.len, none, some (ea.addr s next, width.bytes)⟩
  | .ret => ⟨s.rip, i.len, some (s.regs.rsp, 8), none⟩
  | _ => ⟨s.rip, i.len, none, none⟩

inductive Replay (base stop : Val) : Cpu → List Observation → Cpu → Prop where
  | done (s : Cpu) : Replay base stop s [] s
  | next {s final : Cpu} {i : Instr} {trace : List Observation} :
      s.ms = none → s.rip ≠ stop → fetch base s = some i →
      Replay base stop (step i s) trace final →
      Replay base stop s (observe s i :: trace) final

def kept (s : Cpu) : Cpu :=
  { s with
    regs := {s.regs with rax := 0, rcx := 0, rdx := 0, rsp := 0}
    rip := 0
    mem := default
    flags := {df := s.flags.df}
    oracle := {s.oracle with cursor := 0} }

end Discv5.ENREndpoint.X86_64
