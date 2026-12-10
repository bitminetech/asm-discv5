import Models.Discv5SessionPutX86Image
import Requirements.Discv5SessionFindX86_64
import Requirements.Discv5CopyX86_64

namespace Discv5.SessionPut.X86_64
open X86 Discv5.Baseline

def relative (r : GPR) (delta : Address) : Ea := {base := some r, disp := delta}
private def word (r : GPR) (delta : Address) : Operand := .mem (relative r delta)

def decode : List UInt8 → Option Instr
  | 0x53 :: _ => some ⟨.push .q (.reg .rbx), 1⟩
  | 0x55 :: _ => some ⟨.push .q (.reg .rbp), 1⟩
  | 0x41 :: 0x54 :: _ => some ⟨.push .q (.reg .r12), 2⟩
  | 0x41 :: 0x55 :: _ => some ⟨.push .q (.reg .r13), 2⟩
  | 0x41 :: 0x56 :: _ => some ⟨.push .q (.reg .r14), 2⟩
  | 0x41 :: 0x57 :: _ => some ⟨.push .q (.reg .r15), 2⟩
  | 0x48 :: 0x83 :: 0xec :: 0x08 :: _ => some ⟨.bin .sub .q (.reg .rsp) (.imm 8), 4⟩
  | 0x49 :: 0x89 :: 0xff :: _ => some ⟨.mov .q (.reg .r15) (.reg .rdi), 3⟩
  | 0x48 :: 0x89 :: 0xf3 :: _ => some ⟨.mov .q (.reg .rbx) (.reg .rsi), 3⟩
  | 0x48 :: 0x89 :: 0xd5 :: _ => some ⟨.mov .q (.reg .rbp) (.reg .rdx), 3⟩
  | 0x49 :: 0x89 :: 0xcc :: _ => some ⟨.mov .q (.reg .r12) (.reg .rcx), 3⟩
  | 0x4d :: 0x89 :: 0xc5 :: _ => some ⟨.mov .q (.reg .r13) (.reg .r8), 3⟩
  | 0xe8 :: 0x5e :: 0xff :: 0xff :: 0xff :: _ => some ⟨.call (.rel (-162)), 5⟩
  | 0x49 :: 0x89 :: 0xc6 :: _ => some ⟨.mov .q (.reg .r14) (.reg .rax), 3⟩
  | 0x4d :: 0x85 :: 0xf6 :: _ => some ⟨.bin .test .q (.reg .r14) (.reg .r14), 3⟩
  | 0x75 :: 0x30 :: _ => some ⟨.jcc .ne 48, 2⟩
  | 0x4d :: 0x8b :: 0x77 :: 0x08 :: _ => some ⟨.mov .q (.reg .r14) (word .r15 8), 4⟩
  | 0x49 :: 0x81 :: 0xc6 :: 0xb0 :: 0x0d :: 0x03 :: 0x00 :: _ => some ⟨.bin .add .q (.reg .r14) (.imm 0x30db0), 7⟩
  | 0x4c :: 0x89 :: 0xf1 :: _ => some ⟨.mov .q (.reg .rcx) (.reg .r14), 3⟩
  | 0xba :: 0x00 :: 0x01 :: 0x00 :: 0x00 :: _ => some ⟨.mov .d (.reg .rdx) (.imm 256), 5⟩
  | 0x49 :: 0x8b :: 0x46 :: 0x40 :: _ => some ⟨.mov .q (.reg .rax) (word .r14 64), 4⟩
  | 0x48 :: 0x85 :: 0xc0 :: _ => some ⟨.bin .test .q (.reg .rax) (.reg .rax), 3⟩
  | 0x74 :: 0x14 :: _ => some ⟨.jcc .e 20, 2⟩
  | 0x48 :: 0x3b :: 0x41 :: 0x40 :: _ => some ⟨.bin .cmp .q (.reg .rax) (word .rcx 64), 4⟩
  | 0x49 :: 0x0f :: 0x42 :: 0xce :: _ => some ⟨.cmov .b .q .rcx (.reg .r14), 4⟩
  | 0x49 :: 0x83 :: 0xc6 :: 0x70 :: _ => some ⟨.bin .add .q (.reg .r14) (.imm 112), 4⟩
  | 0x48 :: 0xff :: 0xca :: _ => some ⟨.un .dec .q (.reg .rdx), 3⟩
  | 0x75 :: 0xe6 :: _ => some ⟨.jcc .ne (-26), 2⟩
  | 0x49 :: 0x89 :: 0xce :: _ => some ⟨.mov .q (.reg .r14) (.reg .rcx), 3⟩
  | 0x4c :: 0x89 :: 0xf7 :: _ => some ⟨.mov .q (.reg .rdi) (.reg .r14), 3⟩
  | 0x48 :: 0x89 :: 0xde :: _ => some ⟨.mov .q (.reg .rsi) (.reg .rbx), 3⟩
  | 0xba :: 0x20 :: 0x00 :: 0x00 :: 0x00 :: _ => some ⟨.mov .d (.reg .rdx) (.imm 32), 5⟩
  | 0xe8 :: 0x66 :: 0xe4 :: 0xff :: 0xff :: _ => some ⟨.call (.rel (-7066)), 5⟩
  | 0x49 :: 0x8d :: 0x7e :: 0x20 :: _ => some ⟨.lea .q .rdi (relative .r14 32), 4⟩
  | 0x48 :: 0x89 :: 0xee :: _ => some ⟨.mov .q (.reg .rsi) (.reg .rbp), 3⟩
  | 0xe8 :: 0x55 :: 0xe4 :: 0xff :: 0xff :: _ => some ⟨.call (.rel (-7083)), 5⟩
  | 0x49 :: 0x8b :: 0x04 :: 0x24 :: _ => some ⟨.mov .q (.reg .rax) (word .r12 0), 4⟩
  | 0x49 :: 0x89 :: 0x46 :: 0x48 :: _ => some ⟨.mov .q (word .r14 72) (.reg .rax), 4⟩
  | 0x49 :: 0x8b :: 0x44 :: 0x24 :: 0x08 :: _ => some ⟨.mov .q (.reg .rax) (word .r12 8), 5⟩
  | 0x49 :: 0x89 :: 0x46 :: 0x50 :: _ => some ⟨.mov .q (word .r14 80) (.reg .rax), 4⟩
  | 0x49 :: 0x8b :: 0x45 :: 0x00 :: _ => some ⟨.mov .q (.reg .rax) (word .r13 0), 4⟩
  | 0x49 :: 0x89 :: 0x46 :: 0x58 :: _ => some ⟨.mov .q (word .r14 88) (.reg .rax), 4⟩
  | 0x49 :: 0x8b :: 0x45 :: 0x08 :: _ => some ⟨.mov .q (.reg .rax) (word .r13 8), 4⟩
  | 0x49 :: 0x89 :: 0x46 :: 0x60 :: _ => some ⟨.mov .q (word .r14 96) (.reg .rax), 4⟩
  | 0x49 :: 0xc7 :: 0x46 :: 0x68 :: 0x00 :: 0x00 :: 0x00 :: 0x00 :: _ => some ⟨.mov .q (word .r14 104) (.imm 0), 8⟩
  | 0x49 :: 0x8b :: 0x47 :: 0x18 :: _ => some ⟨.mov .q (.reg .rax) (word .r15 24), 4⟩
  | 0x48 :: 0x83 :: 0xc0 :: 0x01 :: _ => some ⟨.bin .add .q (.reg .rax) (.imm 1), 4⟩
  | 0x48 :: 0x83 :: 0xd8 :: 0x00 :: _ => some ⟨.bin .sbb .q (.reg .rax) (.imm 0), 4⟩
  | 0x49 :: 0x89 :: 0x46 :: 0x40 :: _ => some ⟨.mov .q (word .r14 64) (.reg .rax), 4⟩
  | 0x4c :: 0x89 :: 0xf0 :: _ => some ⟨.mov .q (.reg .rax) (.reg .r14), 3⟩
  | 0x48 :: 0x83 :: 0xc4 :: 0x08 :: _ => some ⟨.bin .add .q (.reg .rsp) (.imm 8), 4⟩
  | 0x41 :: 0x5f :: _ => some ⟨.pop .q (.reg .r15), 2⟩
  | 0x41 :: 0x5e :: _ => some ⟨.pop .q (.reg .r14), 2⟩
  | 0x41 :: 0x5d :: _ => some ⟨.pop .q (.reg .r13), 2⟩
  | 0x41 :: 0x5c :: _ => some ⟨.pop .q (.reg .r12), 2⟩
  | 0x5d :: _ => some ⟨.pop .q (.reg .rbp), 1⟩
  | 0x5b :: _ => some ⟨.pop .q (.reg .rbx), 1⟩
  | 0xc3 :: _ => some ⟨.ret, 1⟩
  | _ => none

def offsets : List Nat := [0, 1, 2, 4, 6, 8, 10, 14, 17, 20, 23, 26, 29, 34, 37, 40, 42, 46, 53, 56, 61, 65, 68, 70, 74, 78, 82, 85, 87, 90, 93, 96, 101, 106, 110, 113, 118, 123, 127, 131, 136, 140, 144, 148, 152, 156, 164, 168, 172, 176, 180, 183, 187, 189, 191, 193, 195, 196, 197]

def instructions : List Instr :=
  [⟨.push .q (.reg .rbx), 1⟩,
   ⟨.push .q (.reg .rbp), 1⟩,
   ⟨.push .q (.reg .r12), 2⟩,
   ⟨.push .q (.reg .r13), 2⟩,
   ⟨.push .q (.reg .r14), 2⟩,
   ⟨.push .q (.reg .r15), 2⟩,
   ⟨.bin .sub .q (.reg .rsp) (.imm 8), 4⟩,
   ⟨.mov .q (.reg .r15) (.reg .rdi), 3⟩,
   ⟨.mov .q (.reg .rbx) (.reg .rsi), 3⟩,
   ⟨.mov .q (.reg .rbp) (.reg .rdx), 3⟩,
   ⟨.mov .q (.reg .r12) (.reg .rcx), 3⟩,
   ⟨.mov .q (.reg .r13) (.reg .r8), 3⟩,
   ⟨.call (.rel (-162)), 5⟩,
   ⟨.mov .q (.reg .r14) (.reg .rax), 3⟩,
   ⟨.bin .test .q (.reg .r14) (.reg .r14), 3⟩,
   ⟨.jcc .ne 48, 2⟩,
   ⟨.mov .q (.reg .r14) (word .r15 8), 4⟩,
   ⟨.bin .add .q (.reg .r14) (.imm 0x30db0), 7⟩,
   ⟨.mov .q (.reg .rcx) (.reg .r14), 3⟩,
   ⟨.mov .d (.reg .rdx) (.imm 256), 5⟩,
   ⟨.mov .q (.reg .rax) (word .r14 64), 4⟩,
   ⟨.bin .test .q (.reg .rax) (.reg .rax), 3⟩,
   ⟨.jcc .e 20, 2⟩,
   ⟨.bin .cmp .q (.reg .rax) (word .rcx 64), 4⟩,
   ⟨.cmov .b .q .rcx (.reg .r14), 4⟩,
   ⟨.bin .add .q (.reg .r14) (.imm 112), 4⟩,
   ⟨.un .dec .q (.reg .rdx), 3⟩,
   ⟨.jcc .ne (-26), 2⟩,
   ⟨.mov .q (.reg .r14) (.reg .rcx), 3⟩,
   ⟨.mov .q (.reg .rdi) (.reg .r14), 3⟩,
   ⟨.mov .q (.reg .rsi) (.reg .rbx), 3⟩,
   ⟨.mov .d (.reg .rdx) (.imm 32), 5⟩,
   ⟨.call (.rel (-7066)), 5⟩,
   ⟨.lea .q .rdi (relative .r14 32), 4⟩,
   ⟨.mov .q (.reg .rsi) (.reg .rbp), 3⟩,
   ⟨.mov .d (.reg .rdx) (.imm 32), 5⟩,
   ⟨.call (.rel (-7083)), 5⟩,
   ⟨.mov .q (.reg .rax) (word .r12 0), 4⟩,
   ⟨.mov .q (word .r14 72) (.reg .rax), 4⟩,
   ⟨.mov .q (.reg .rax) (word .r12 8), 5⟩,
   ⟨.mov .q (word .r14 80) (.reg .rax), 4⟩,
   ⟨.mov .q (.reg .rax) (word .r13 0), 4⟩,
   ⟨.mov .q (word .r14 88) (.reg .rax), 4⟩,
   ⟨.mov .q (.reg .rax) (word .r13 8), 4⟩,
   ⟨.mov .q (word .r14 96) (.reg .rax), 4⟩,
   ⟨.mov .q (word .r14 104) (.imm 0), 8⟩,
   ⟨.mov .q (.reg .rax) (word .r15 24), 4⟩,
   ⟨.bin .add .q (.reg .rax) (.imm 1), 4⟩,
   ⟨.bin .sbb .q (.reg .rax) (.imm 0), 4⟩,
   ⟨.mov .q (word .r14 64) (.reg .rax), 4⟩,
   ⟨.mov .q (.reg .rax) (.reg .r14), 3⟩,
   ⟨.bin .add .q (.reg .rsp) (.imm 8), 4⟩,
   ⟨.pop .q (.reg .r15), 2⟩,
   ⟨.pop .q (.reg .r14), 2⟩,
   ⟨.pop .q (.reg .r13), 2⟩,
   ⟨.pop .q (.reg .r12), 2⟩,
   ⟨.pop .q (.reg .rbp), 1⟩,
   ⟨.pop .q (.reg .rbx), 1⟩,
   ⟨.ret, 1⟩]

abbrev Site := Fin 59

def sitePC (base : Address) (i : Site) : Address := base + BitVec.ofNat 64 offsets[i.val]!
def instructionAt (i : Site) : Instr := instructions[i.val]!

def memoryImage (base : Address) (m : Mem) : List UInt8 :=
  (List.range Image.x86_64.length).map (fun i => UInt8.ofBitVec (m.read (base + BitVec.ofNat 64 i)))

def ImageLoaded (base : Address) (m : Mem) : Prop := memoryImage base m = Image.x86_64

def findTarget (base : Address) : Address := base - 128#64
def copyTarget (base : Address) : Address := base - 6960#64

def fetch (base : Address) (s : Cpu) : Option Instr :=
  let off := (s.rip - base).toNat
  let copyOff := (s.rip - copyTarget base).toNat
  if off < Image.x86_64.length then
    if off ∈ offsets then decode ((memoryImage base s.mem).drop off) else none
  else if copyOff < Discv5.Copy.Image.x86_64.length then
    Discv5.Copy.X86_64.fetch (copyTarget base) s
  else Discv5.SessionFind.X86_64.fetch (findTarget base) s

abbrev Access := Discv5.SessionFind.X86_64.Access

def observe (s : Cpu) (i : Instr) : Access :=
  let next := s.rip + BitVec.ofNat 64 i.len
  match i.op with
  | .repstrop .rep .movs .b =>
      if s.regs.rcx = 0 then ⟨s.rip, i.len, none, none⟩
      else ⟨s.rip, i.len, some (s.regs.rsi, 1), some (s.regs.rdi, 1)⟩
  | .push .q _ | .call (.rel _) => ⟨s.rip, i.len, none, some (s.regs.rsp - 8#64, 8)⟩
  | .pop .q _ | .ret => ⟨s.rip, i.len, some (s.regs.rsp, 8), none⟩
  | .mov .q (.reg _) (.mem ea) | .bin .cmp .q (.mem ea) (.imm _) |
    .bin .cmp .q (.reg _) (.mem ea) => ⟨s.rip, i.len, some (ea.addr s next, 8), none⟩
  | .mov .q (.mem ea) _ => ⟨s.rip, i.len, none, some (ea.addr s next, 8)⟩
  | .movx .zero .d .b _ (.mem ea) | .bin .cmp .b (.mem ea) (.imm _) |
    .bin .xor .b (.reg _) (.mem ea) => ⟨s.rip, i.len, some (ea.addr s next, 1), none⟩
  | _ => ⟨s.rip, i.len, none, none⟩

inductive Replay (base stop : Address) : Cpu → List Access → Cpu → Prop where
  | done (s : Cpu) : Replay base stop s [] s
  | next {s t : Cpu} {i : Instr} {xs : List Access}
      (live : s.ms = none) (inside : s.rip ≠ stop) (fetched : fetch base s = some i)
      (rest : Replay base stop (step i s) xs t) : Replay base stop s (observe s i :: xs) t

end Discv5.SessionPut.X86_64
