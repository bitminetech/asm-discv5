import X86.Semantics
import Models.Discv5IPLANImage
import Reference.Discv5IPLAN

namespace Discv5.IPLAN.X86_64

open X86

private def imm32 (a b c d : UInt8) : Val :=
  (d.toBitVec ++ c.toBitVec ++ b.toBitVec ++ a.toBitVec).zeroExtend 64

private def ea (r : GPR) (disp : UInt8 := 0) : Ea :=
  { base := some r, disp := disp.toBitVec.signExtend 64 }

def decode : List UInt8 → Option Instr
  | 0x48 :: 0x8d :: 0x77 :: off :: _ => some ⟨.lea .q .rsi (ea .rdi off), 4⟩
  | 0x48 :: 0x83 :: 0x7f :: off :: n :: _ => some ⟨.bin .cmp .q (.mem (ea .rdi off)) (.imm (n.toBitVec.signExtend 64)), 5⟩
  | 0x48 :: 0x8b :: 0x0e :: _ => some ⟨.mov .q (.reg .rcx) (.mem (ea .rsi)), 3⟩
  | 0x48 :: 0x8b :: 0x56 :: off :: _ => some ⟨.mov .q (.reg .rdx) (.mem (ea .rsi off)), 4⟩
  | 0x48 :: 0x85 :: 0xc9 :: _ => some ⟨.bin .test .q (.reg .rcx) (.reg .rcx), 3⟩
  | 0xb8 :: a :: b :: c :: d :: _ => some ⟨.mov .d (.reg .rax) (.imm (imm32 a b c d)), 5⟩
  | 0x48 :: 0xc1 :: 0xe0 :: n :: _ => some ⟨.shift .shl .q (.reg .rax) (.imm8 n.toBitVec), 4⟩
  | 0x48 :: 0x39 :: 0xc2 :: _ => some ⟨.bin .cmp .q (.reg .rdx) (.reg .rax), 3⟩
  | 0x89 :: 0xd0 :: _ => some ⟨.mov .d (.reg .rax) (.reg .rdx), 2⟩
  | 0x89 :: 0xc1 :: _ => some ⟨.mov .d (.reg .rcx) (.reg .rax), 2⟩
  | 0x48 :: 0x83 :: 0xc6 :: n :: _ => some ⟨.bin .add .q (.reg .rsi) (.imm (n.toBitVec.signExtend 64)), 4⟩
  | 0x0f :: 0xb6 :: 0x06 :: _ => some ⟨.movx .zero .d .b .rax (.mem (ea .rsi)), 3⟩
  | 0x0f :: 0xb6 :: 0x4e :: off :: _ => some ⟨.movx .zero .d .b .rcx (.mem (ea .rsi off)), 4⟩
  | 0x81 :: 0xe1 :: a :: b :: c :: d :: _ => some ⟨.bin .and .d (.reg .rcx) (.imm (imm32 a b c d)), 6⟩
  | 0x81 :: 0xf9 :: a :: b :: c :: d :: _ => some ⟨.bin .cmp .d (.reg .rcx) (.imm (imm32 a b c d)), 6⟩
  | 0x3d :: a :: b :: c :: d :: _ => some ⟨.bin .cmp .d (.reg .rax) (.imm (imm32 a b c d)), 5⟩
  | 0x83 :: 0xf8 :: n :: _ => some ⟨.bin .cmp .d (.reg .rax) (.imm (n.toBitVec.signExtend 64)), 3⟩
  | 0x83 :: 0xf9 :: n :: _ => some ⟨.bin .cmp .d (.reg .rcx) (.imm (n.toBitVec.signExtend 64)), 3⟩
  | 0x74 :: d :: _ => some ⟨.jcc .e (d.toBitVec.signExtend 64), 2⟩
  | 0x75 :: d :: _ => some ⟨.jcc .ne (d.toBitVec.signExtend 64), 2⟩
  | 0x0f :: 0x84 :: a :: b :: c :: d :: _ =>
    some ⟨.jcc .e ((imm32 a b c d).truncate 32 |>.signExtend 64), 6⟩
  | 0xeb :: d :: _ => some ⟨.jmp (.rel (d.toBitVec.signExtend 64)), 2⟩
  | 0x31 :: 0xc0 :: _ => some ⟨.bin .xor .d (.reg .rax) (.reg .rax), 2⟩
  | 0xc3 :: _ => some ⟨.ret, 1⟩
  | _ => none

def instructions : List Instr :=
  [⟨.lea .q .rsi { base := some .rdi, disp := 16 }, 4⟩,
   ⟨.bin .cmp .q (.mem { base := some .rdi, disp := 0x8 }) (.imm 0x4), 5⟩,
   ⟨.jcc .e 91, 2⟩,
   ⟨.mov .q (.reg .rcx) (.mem { base := some .rsi, disp := 0 }), 3⟩,
   ⟨.mov .q (.reg .rdx) (.mem { base := some .rsi, disp := 0x8 }), 4⟩,
   ⟨.bin .test .q (.reg .rcx) (.reg .rcx), 3⟩,
   ⟨.jcc .ne 33, 2⟩,
   ⟨.mov .d (.reg .rax) (.imm 0x1), 5⟩,
   ⟨.shift .shl .q (.reg .rax) (.imm8 0x38), 4⟩,
   ⟨.bin .cmp .q (.reg .rdx) (.reg .rax), 3⟩,
   ⟨.jcc .e 133, 6⟩,
   ⟨.mov .d (.reg .rax) (.reg .rdx), 2⟩,
   ⟨.bin .cmp .d (.reg .rax) (.imm 0xffff0000), 5⟩,
   ⟨.jcc .ne 121, 2⟩,
   ⟨.bin .add .q (.reg .rsi) (.imm 0xc), 4⟩,
   ⟨.jmp (.rel 46), 2⟩,
   ⟨.movx .zero .d .b .rax (.mem { base := some .rsi, disp := 0 }), 3⟩,
   ⟨.mov .d (.reg .rcx) (.reg .rax), 2⟩,
   ⟨.bin .and .d (.reg .rcx) (.imm 0xfe), 6⟩,
   ⟨.bin .cmp .d (.reg .rcx) (.imm 0xfc), 6⟩,
   ⟨.jcc .e 99, 2⟩,
   ⟨.bin .cmp .d (.reg .rax) (.imm 0xfe), 5⟩,
   ⟨.jcc .ne 89, 2⟩,
   ⟨.movx .zero .d .b .rcx (.mem { base := some .rsi, disp := 0x1 }), 4⟩,
   ⟨.bin .and .d (.reg .rcx) (.imm 0xc0), 6⟩,
   ⟨.bin .cmp .d (.reg .rcx) (.imm 0x80), 6⟩,
   ⟨.jcc .e 74, 2⟩,
   ⟨.jmp (.rel 69), 2⟩,
   ⟨.movx .zero .d .b .rax (.mem { base := some .rsi, disp := 0 }), 3⟩,
   ⟨.movx .zero .d .b .rcx (.mem { base := some .rsi, disp := 0x1 }), 4⟩,
   ⟨.bin .cmp .d (.reg .rax) (.imm 0x7f), 3⟩,
   ⟨.jcc .e 60, 2⟩,
   ⟨.bin .cmp .d (.reg .rax) (.imm 0xa), 3⟩,
   ⟨.jcc .e 55, 2⟩,
   ⟨.bin .cmp .d (.reg .rax) (.imm 0xac), 5⟩,
   ⟨.jcc .ne 13, 2⟩,
   ⟨.bin .and .d (.reg .rcx) (.imm 0xf0), 6⟩,
   ⟨.bin .cmp .d (.reg .rcx) (.imm 0x10), 3⟩,
   ⟨.jcc .e 37, 2⟩,
   ⟨.jmp (.rel 32), 2⟩,
   ⟨.bin .cmp .d (.reg .rax) (.imm 0xc0), 5⟩,
   ⟨.jcc .ne 10, 2⟩,
   ⟨.bin .cmp .d (.reg .rcx) (.imm 0xa8), 6⟩,
   ⟨.jcc .e 20, 2⟩,
   ⟨.jmp (.rel 15), 2⟩,
   ⟨.bin .cmp .d (.reg .rax) (.imm 0xa9), 5⟩,
   ⟨.jcc .ne 8, 2⟩,
   ⟨.bin .cmp .d (.reg .rcx) (.imm 0xfe), 6⟩,
   ⟨.jcc .e 3, 2⟩,
   ⟨.bin .xor .d (.reg .rax) (.reg .rax), 2⟩,
   ⟨.ret, 1⟩,
   ⟨.mov .d (.reg .rax) (.imm 0x1), 5⟩,
   ⟨.ret, 1⟩]

def offsets : List Nat :=
  [0, 4, 9, 11, 14, 18, 21, 23, 28, 32, 35, 41, 43, 48, 50, 54, 56, 59, 61, 67, 73, 75, 80, 82, 86, 92, 98, 100, 102, 105, 109, 112, 114, 117, 119, 124, 126, 132, 135, 137, 139, 144, 146, 152, 154, 156, 161, 163, 169, 171, 173, 174, 179]

abbrev Site := Fin 53

def instructionAt (i : Site) : Instr := instructions[i.val]'(by exact i.isLt)
def pcAt (base : Val) (i : Site) : Val := base + BitVec.ofNat 64 offsets[i.val]!

def memoryImage (base : Val) (mem : Mem) : List UInt8 :=
  (List.range Image.x86_64.length).map fun i => UInt8.ofBitVec (mem.read (base + BitVec.ofNat 64 i))

def ImageLoaded (base : Val) (mem : Mem) : Prop := memoryImage base mem = Image.x86_64

def fetch (base : Val) (s : Cpu) : Option Instr :=
  let offset := (s.rip - base).toNat
  if offset ∈ offsets then decode ((memoryImage base s.mem).drop offset) else none

def continuation (s : Cpu) : Val := s.mem.readSize .q s.regs.rsp

def endpointAddress (m : Mem) (p : Val) : AddressBytes :=
  ⟨m.readSize .q (p + 16), m.readSize .q (p + 24)⟩

structure Observation where
  pc : Val
  width : Nat
  read : Option (Val × Nat) := none
  deriving DecidableEq

def observe (s : Cpu) (instruction : Instr) : Observation :=
  let next := s.rip + BitVec.ofNat 64 instruction.len
  ⟨s.rip, instruction.len,
    match instruction.op with
    | .bin .cmp .q (.mem addr) (.imm _) | .mov .q (.reg _) (.mem addr) =>
      some (addr.addr s next, 8)
    | .movx .zero .d .b _ (.mem addr) => some (addr.addr s next, 1)
    | .ret => some (s.regs.rsp, 8)
    | _ => none⟩

inductive Replay (base stop : Val) : Cpu → List Observation → Cpu → Prop where
  | done (s : Cpu) : Replay base stop s [] s
  | next {s final : Cpu} {instruction : Instr} {tail : List Observation} :
      s.ms = none → s.rip ≠ stop → fetch base s = some instruction →
      Replay base stop (step instruction s) tail final →
      Replay base stop s (observe s instruction :: tail) final

def kept (s : Cpu) : Cpu :=
  { s with
    regs := { s.regs with rax := 0, rcx := 0, rdx := 0, rsi := 0, rsp := 0 }
    rip := 0
    flags := { df := s.flags.df }
    oracle := { s.oracle with cursor := 0 } }

def readsData (i : Instr) : Bool :=
  match i.op with
  | .bin .cmp .q (.mem _) (.imm _) | .mov .q (.reg _) (.mem _) |
    .movx .zero .d .b _ (.mem _) | .ret => true
  | _ => false

def AtSite (base : Val) (event : Observation) : Prop :=
  ∃ i : Site, event.pc = pcAt base i ∧ event.width = (instructionAt i).len ∧
    event.read.isSome = readsData (instructionAt i)

def inputFamily (s : Cpu) : Val := s.mem.readSize .q (s.regs.rdi + 8)

def inputAddress (s : Cpu) : AddressBytes :=
  ⟨s.mem.readSize .q (s.regs.rdi + 16), s.mem.readSize .q (s.regs.rdi + 16 + 8)⟩

/-- The exact linked body uses register operations, ordinary reads and control
transfers. The two RETs consume the caller slot. No opcode can issue a store,
an external call, or an operating system transition. -/
inductive ReadOnly : Instr → Prop where
  | address (reg : GPR) (ea : Ea) (n : Nat) : ReadOnly ⟨.lea .q reg ea, n⟩
  | immediate (sz : Size) (reg : GPR) (value : Val) (n : Nat) :
      ReadOnly ⟨.mov sz (.reg reg) (.imm value), n⟩
  | move (sz : Size) (dst src : GPR) (n : Nat) : ReadOnly ⟨.mov sz (.reg dst) (.reg src), n⟩
  | word (reg : GPR) (ea : Ea) (n : Nat) : ReadOnly ⟨.mov .q (.reg reg) (.mem ea), n⟩
  | octet (reg : GPR) (ea : Ea) (n : Nat) : ReadOnly ⟨.movx .zero .d .b reg (.mem ea), n⟩
  | compare (ea : Ea) (value : Val) (n : Nat) : ReadOnly ⟨.bin .cmp .q (.mem ea) (.imm value), n⟩
  | binaryReg (op : BinKind) (sz : Size) (dst src : GPR) (n : Nat) :
      ReadOnly ⟨.bin op sz (.reg dst) (.reg src), n⟩
  | binaryImm (op : BinKind) (sz : Size) (reg : GPR) (value : Val) (n : Nat) :
      ReadOnly ⟨.bin op sz (.reg reg) (.imm value), n⟩
  | shift (reg : GPR) (value : BitVec 8) (n : Nat) :
      ReadOnly ⟨.shift .shl .q (.reg reg) (.imm8 value), n⟩
  | conditional (cc : Cc) (delta : Val) (n : Nat) : ReadOnly ⟨.jcc cc delta, n⟩
  | jump (delta : Val) (n : Nat) : ReadOnly ⟨.jmp (.rel delta), n⟩
  | ret (n : Nat) : ReadOnly ⟨.ret, n⟩

end Discv5.IPLAN.X86_64
