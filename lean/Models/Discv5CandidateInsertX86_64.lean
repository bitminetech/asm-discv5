import Models.Discv5CandidateFindX86_64
import Std.Tactic.BVDecide

namespace Discv5.CandidateInsert.X86_64

open X86

/-- Linked x86-64 implementation, excluding alignment padding. -/
def image : List UInt8 :=
 [ 0x53,0x55,0x41,0x54,0x41,0x55,0x41,0x56,0x41,0x57,0x48,0x83,0xec,0x08,
0x49,0x89,0xff,0x48,0x89,0xf3,0x48,0x89,0xd5,0x49,0x8b,0x7f,0x08,0x48,
0x83,0xc7,0x48,0x48,0x89,0xee,0xba,0x20,0x00,0x00,0x00,0xe8,0xf4,0xd3,
0xff,0xff,0x48,0x85,0xc0,0x0f,0x85,0xb0,0x00,0x00,0x00,0x48,0x89,0xdf,
0x48,0x89,0xee,0xe8,0x20,0xff,0xff,0xff,0x48,0x85,0xc0,0x0f,0x85,0x9c,
0x00,0x00,0x00,0x4c,0x8b,0x6b,0x30,0x45,0x31,0xe4,0x4d,0x39,0xec,0x73,
0x1e,0x49,0x6b,0xf4,0x70,0x48,0x8d,0x74,0x33,0x38,0x48,0x89,0xef,0x48,
0x89,0xda,0xe8,0x57,0xff,0xff,0xff,0x48,0x85,0xc0,0x75,0x05,0x49,0xff,
0xc4,0xeb,0xdd,0x49,0x83,0xfc,0x10,0x73,0x6c,0x49,0x83,0xfd,0x10,0x72,
0x06,0x41,0xbd,0x0f,0x00,0x00,0x00,0x4d,0x39,0xe5,0x76,0x1c,0x49,0xff,
0xcd,0x49,0x6b,0xf5,0x70,0x48,0x8d,0x74,0x33,0x38,0x48,0x8d,0x7e,0x70,
0xba,0x70,0x00,0x00,0x00,0xe8,0x5c,0xd3,0xff,0xff,0xeb,0xdf,0x4d,0x6b,
0xf4,0x70,0x4e,0x8d,0x74,0x33,0x38,0x4c,0x89,0xf7,0x48,0x89,0xee,0xba,
0x68,0x00,0x00,0x00,0xe8,0x41,0xd3,0xff,0xff,0x49,0xc7,0x46,0x68,0x00,
0x00,0x00,0x00,0x48,0x8b,0x43,0x30,0x48,0xff,0xc0,0xb9,0x10,0x00,0x00,
0x00,0x48,0x39,0xc8,0x48,0x0f,0x47,0xc1,0x48,0x89,0x43,0x30,0xb8,0x01,
0x00,0x00,0x00,0xeb,0x02,0x31,0xc0,0x48,0x83,0xc4,0x08,0x41,0x5f,0x41,
0x5e,0x41,0x5d,0x41,0x5c,0x5d,0x5b,0xc3 ]

set_option maxRecDepth 2048 in
theorem image_length : image.length = 246 := by decide

/-- Instruction-start offsets within the linked implementation. -/
def offsets : List Nat :=
  [0,1,2,4,6,8,10,14,17,20,23,27,31,34,39,44,47,53,56,59,64,67,73,77,80,83,85,89,94,97,100,105,108,110,113,115,119,121,125,127,133,136,138,141,145,150,154,159,164,166,170,175,178,181,186,191,199,203,206,211,214,218,222,227,229,231,235,237,239,241,243,244,245]


private def word (base : GPR) (disp : Val) : Operand :=
  .mem {base := some base, disp := disp}

def decode : List UInt8 → Option Instr
  | 0x49 :: 0x89 :: 0xff :: _ => some ⟨.mov .q (.reg .r15) (.reg .rdi), 3⟩
  | 0x48 :: 0x89 :: 0xf3 :: _ => some ⟨.mov .q (.reg .rbx) (.reg .rsi), 3⟩
  | 0x48 :: 0x89 :: 0xd5 :: _ => some ⟨.mov .q (.reg .rbp) (.reg .rdx), 3⟩
  | 0x49 :: 0x8b :: 0x7f :: 0x08 :: _ => some ⟨.mov .q (.reg .rdi) (word .r15 8), 4⟩
  | 0x48 :: 0x83 :: 0xc7 :: 0x48 :: _ => some ⟨.bin .add .q (.reg .rdi) (.imm 72), 4⟩
  | 0x0f :: 0x85 :: 0xb0 :: 0x00 :: 0x00 :: 0x00 :: _ => some ⟨.jcc .ne 176, 6⟩
  | 0x0f :: 0x85 :: 0x9c :: 0x00 :: 0x00 :: 0x00 :: _ => some ⟨.jcc .ne 156, 6⟩
  | 0x48 :: 0x89 :: 0xdf :: _ => some ⟨.mov .q (.reg .rdi) (.reg .rbx), 3⟩
  | 0x4c :: 0x8b :: 0x6b :: 0x30 :: _ => some ⟨.mov .q (.reg .r13) (word .rbx 48), 4⟩
  | 0x4d :: 0x39 :: 0xec :: _ => some ⟨.bin .cmp .q (.reg .r12) (.reg .r13), 3⟩
  | 0x73 :: 0x1e :: _ => some ⟨.jcc .ae 30, 2⟩
  | 0x49 :: 0x6b :: 0xf4 :: 0x70 :: _ => some ⟨.imulr .q .rsi (.reg .r12) (some 112), 4⟩
  | 0x48 :: 0x8d :: 0x74 :: 0x33 :: 0x38 :: _ => some ⟨.lea .q .rsi {base := some .rbx, index := some .rsi, disp := 56}, 5⟩
  | 0x48 :: 0x89 :: 0xef :: _ => some ⟨.mov .q (.reg .rdi) (.reg .rbp), 3⟩
  | 0x48 :: 0x89 :: 0xda :: _ => some ⟨.mov .q (.reg .rdx) (.reg .rbx), 3⟩
  | 0xeb :: 0xdd :: _ => some ⟨.jmp (.rel (-35)), 2⟩
  | 0x49 :: 0x83 :: 0xfc :: 0x10 :: _ => some ⟨.bin .cmp .q (.reg .r12) (.imm 16), 4⟩
  | 0x73 :: 0x6c :: _ => some ⟨.jcc .ae 108, 2⟩
  | 0x49 :: 0x83 :: 0xfd :: 0x10 :: _ => some ⟨.bin .cmp .q (.reg .r13) (.imm 16), 4⟩
  | 0x72 :: 0x06 :: _ => some ⟨.jcc .b 6, 2⟩
  | 0x41 :: 0xbd :: 0x0f :: 0x00 :: 0x00 :: 0x00 :: _ => some ⟨.mov .d (.reg .r13) (.imm 15), 6⟩
  | 0x4d :: 0x39 :: 0xe5 :: _ => some ⟨.bin .cmp .q (.reg .r13) (.reg .r12), 3⟩
  | 0x76 :: 0x1c :: _ => some ⟨.jcc .be 28, 2⟩
  | 0x49 :: 0xff :: 0xcd :: _ => some ⟨.un .dec .q (.reg .r13), 3⟩
  | 0x49 :: 0x6b :: 0xf5 :: 0x70 :: _ => some ⟨.imulr .q .rsi (.reg .r13) (some 112), 4⟩
  | 0x48 :: 0x8d :: 0x7e :: 0x70 :: _ => some ⟨.lea .q .rdi {base := some .rsi, disp := 112}, 4⟩
  | 0xba :: 0x70 :: 0x00 :: 0x00 :: 0x00 :: _ => some ⟨.mov .d (.reg .rdx) (.imm 112), 5⟩
  | 0xeb :: 0xdf :: _ => some ⟨.jmp (.rel (-33)), 2⟩
  | 0x4d :: 0x6b :: 0xf4 :: 0x70 :: _ => some ⟨.imulr .q .r14 (.reg .r12) (some 112), 4⟩
  | 0x4e :: 0x8d :: 0x74 :: 0x33 :: 0x38 :: _ => some ⟨.lea .q .r14 {base := some .rbx, index := some .r14, disp := 56}, 5⟩
  | 0x4c :: 0x89 :: 0xf7 :: _ => some ⟨.mov .q (.reg .rdi) (.reg .r14), 3⟩
  | 0xba :: 0x68 :: 0x00 :: 0x00 :: 0x00 :: _ => some ⟨.mov .d (.reg .rdx) (.imm 104), 5⟩
  | 0x49 :: 0xc7 :: 0x46 :: 0x68 :: 0x00 :: 0x00 :: 0x00 :: 0x00 :: _ => some ⟨.mov .q (word .r14 104) (.imm 0), 8⟩
  | 0x48 :: 0x8b :: 0x43 :: 0x30 :: _ => some ⟨.mov .q (.reg .rax) (word .rbx 48), 4⟩
  | 0x48 :: 0xff :: 0xc0 :: _ => some ⟨.un .inc .q (.reg .rax), 3⟩
  | 0xb9 :: 0x10 :: 0x00 :: 0x00 :: 0x00 :: _ => some ⟨.mov .d (.reg .rcx) (.imm 16), 5⟩
  | 0x48 :: 0x39 :: 0xc8 :: _ => some ⟨.bin .cmp .q (.reg .rax) (.reg .rcx), 3⟩
  | 0x48 :: 0x0f :: 0x47 :: 0xc1 :: _ => some ⟨.cmov .a .q .rax (.reg .rcx), 4⟩
  | 0x48 :: 0x89 :: 0x43 :: 0x30 :: _ => some ⟨.mov .q (word .rbx 48) (.reg .rax), 4⟩
  | 0xb8 :: 0x01 :: 0x00 :: 0x00 :: 0x00 :: _ => some ⟨.mov .d (.reg .rax) (.imm 1), 5⟩
  | bytes => Discv5.CandidateFind.X86_64.decode bytes

set_option maxRecDepth 2048 in
 theorem all_offsets_decode : ∀ i ∈ offsets, (decode (image.drop i)).isSome = true := by decide

set_option maxRecDepth 2048 in
 theorem call_decodes :
    decode (image.drop 39) = some ⟨.call (.rel (-11276)), 5⟩ ∧
    decode (image.drop 59) = some ⟨.call (.rel (-224)), 5⟩ ∧
    decode (image.drop 100) = some ⟨.call (.rel (-169)), 5⟩ ∧
    decode (image.drop 159) = some ⟨.call (.rel (-11428)), 5⟩ ∧
    decode (image.drop 186) = some ⟨.call (.rel (-11455)), 5⟩ := by decide

def instructions : List Instr := offsets.map fun off => (decode (image.drop off)).getD default

abbrev Site := Fin 73

def instructionAt (i : Site) : Instr := instructions[i.val]!

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
 theorem checked_decoding : ∀ i : Site, decode (image.drop offsets[i.val]!) = some (instructionAt i) := by
  decide +kernel


set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
 theorem encoded_extents :
    (instructions.map Instr.len).scanl Nat.add 0 = offsets ++ [image.length] := by
  decide +kernel

def sitePC (base : BitVec 64) (i : Site) : BitVec 64 :=
  base + BitVec.ofNat 64 offsets[i.val]!

def equalPC (base : BitVec 64) : BitVec 64 := base - 11232#64
def findPC (base : BitVec 64) : BitVec 64 := base - 160#64
def closerPC (base : BitVec 64) : BitVec 64 := base - 64#64
def copyPC (base : BitVec 64) : BitVec 64 := base - 11264#64

theorem call_targets (base : BitVec 64) :
    base + 44#64 - 11276#64 = equalPC base ∧
    base + 64#64 - 224#64 = findPC base ∧
    base + 105#64 - 169#64 = closerPC base ∧
    base + 164#64 - 11428#64 = copyPC base ∧
    base + 191#64 - 11455#64 = copyPC base := by
  simp only [equalPC, findPC, closerPC, copyPC]
  bv_decide

def memoryImage (base : BitVec 64) (mem : Mem) : List UInt8 :=
  (List.range image.length).map fun i => UInt8.ofBitVec (mem.read (base + BitVec.ofNat 64 i))

def ImageLoaded (base : BitVec 64) (mem : Mem) : Prop := memoryImage base mem = image

def fetch (base : BitVec 64) (s : Cpu) : Option Instr :=
  let offset := (s.rip - base).toNat
  if offset ∈ offsets then decode ((memoryImage base s.mem).drop offset) else none

abbrev Access := Discv5.CandidateFind.X86_64.Access

def observe (s : Cpu) (i : Instr) : Access :=
  let next := s.rip + BitVec.ofNat 64 i.len
  match i.op with
  | .push .q _ | .call (.rel _) => ⟨s.rip, i.len, none, some (s.regs.rsp - 8#64, 8)⟩
  | .pop .q _ | .ret => ⟨s.rip, i.len, some (s.regs.rsp, 8), none⟩
  | .repstrop .rep .movs .b =>
    if s.regs.rcx = 0 then ⟨s.rip, i.len, none, none⟩
    else ⟨s.rip, i.len, some (s.regs.rsi, 1), some (s.regs.rdi, 1)⟩
  | .movx .zero .d .b _ (.mem ea) | .bin .cmp .b (.mem ea) (.imm _) |
    .bin .xor .b (.reg _) (.mem ea) => ⟨s.rip, i.len, some (ea.addr s next, 1), none⟩
  | .bin .cmp .q (.reg _) (.mem ea) => ⟨s.rip, i.len, some (ea.addr s next, 8), none⟩
  | .mov .q (.reg _) (.mem ea) => ⟨s.rip, i.len, some (ea.addr s next, 8), none⟩
  | .mov .q (.mem ea) _ => ⟨s.rip, i.len, none, some (ea.addr s next, 8)⟩
  | _ => ⟨s.rip, i.len, none, none⟩

inductive Replay (base stop : BitVec 64) : Cpu → List Access → Cpu → Prop where
  | done (s : Cpu) : Replay base stop s [] s
  | next {s final : Cpu} {i : Instr} {tail : List Access} :
      s.ms = none → s.rip ≠ stop → fetch base s = some i →
      Replay base stop (step i s) tail final → Replay base stop s (observe s i :: tail) final

end Discv5.CandidateInsert.X86_64
