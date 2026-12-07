import Requirements.Discv5RLPHeaderX86_64
import Requirements.Discv5CopyX86_64
import Models.Discv5MsgFinishX86_64Image
import Reference.Discv5MsgFinish

namespace Discv5.MsgFinish.X86_64

open X86 Discv5.Baseline

def relative (r : GPR) (delta : Address) : Ea := {base := some r, disp := delta}

private def rel32 (a b c d : UInt8) : Val :=
  (d.toBitVec ++ c.toBitVec ++ b.toBitVec ++ a.toBitVec).signExtend 64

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
  | 0x49 :: 0x8d :: 0x87 :: 0x08 :: 0x2b :: 0x00 :: 0x00 :: _ =>
    some ⟨.lea .q .rax (relative .r15 11016), 7⟩
  | 0x48 :: 0x89 :: 0xd5 :: _ => some ⟨.mov .q (.reg .rbp) (.reg .rdx), 3⟩
  | 0x48 :: 0x29 :: 0xc5 :: _ => some ⟨.bin .sub .q (.reg .rbp) (.reg .rax), 3⟩
  | 0x4d :: 0x8d :: 0xa7 :: 0x60 :: 0x15 :: 0x00 :: 0x00 :: _ =>
    some ⟨.lea .q .r12 (relative .r15 5472), 7⟩
  | 0x49 :: 0xc7 :: 0x44 :: 0x24 :: 0x10 :: 0 :: 0 :: 0 :: 0 :: _ =>
    some ⟨.mov .q (.mem (relative .r12 16)) (.imm 0), 9⟩
  | 0x49 :: 0xc7 :: 0x04 :: 0x24 :: 0x18 :: 0x05 :: 0 :: 0 :: _ =>
    some ⟨.mov .q (.mem (relative .r12 0)) (.imm 1304), 8⟩
  | 0x49 :: 0xc7 :: 0x44 :: 0x24 :: 0x08 :: 0x18 :: 0 :: 0 :: 0 :: _ =>
    some ⟨.mov .q (.mem (relative .r12 8)) (.imm 24), 9⟩
  | 0x41 :: 0x88 :: 0x5c :: 0x24 :: 0x18 :: _ =>
    some ⟨.mov .b (.mem (relative .r12 24)) (.reg .rbx), 5⟩
  | 0x49 :: 0x8d :: 0x7c :: 0x24 :: 0x19 :: _ =>
    some ⟨.lea .q .rdi (relative .r12 25), 5⟩
  | 0x48 :: 0x89 :: 0xee :: _ => some ⟨.mov .q (.reg .rsi) (.reg .rbp), 3⟩
  | 0xba :: 0xc0 :: 0 :: 0 :: 0 :: _ => some ⟨.mov .d (.reg .rdx) (.imm 192), 5⟩
  | 0x48 :: 0x89 :: 0xc7 :: _ => some ⟨.mov .q (.reg .rdi) (.reg .rax), 3⟩
  | 0x49 :: 0x8d :: 0xb7 :: 0x08 :: 0x2b :: 0x00 :: 0x00 :: _ =>
    some ⟨.lea .q .rsi (relative .r15 11016), 7⟩
  | 0x48 :: 0x89 :: 0xea :: _ => some ⟨.mov .q (.reg .rdx) (.reg .rbp), 3⟩
  | 0x49 :: 0x8d :: 0x4c :: 0x24 :: 0x18 :: _ =>
    some ⟨.lea .q .rcx (relative .r12 24), 5⟩
  | 0x48 :: 0x29 :: 0xc8 :: _ => some ⟨.bin .sub .q (.reg .rax) (.reg .rcx), 3⟩
  | 0x49 :: 0x89 :: 0x44 :: 0x24 :: 0x10 :: _ =>
    some ⟨.mov .q (.mem (relative .r12 16)) (.reg .rax), 5⟩
  | 0xe8 :: a :: b :: c :: d :: _ => some ⟨.call (.rel (rel32 a b c d)), 5⟩
  | 0x48 :: 0x83 :: 0xc4 :: 0x08 :: _ => some ⟨.bin .add .q (.reg .rsp) (.imm 8), 4⟩
  | 0x41 :: 0x5f :: _ => some ⟨.pop .q (.reg .r15), 2⟩
  | 0x41 :: 0x5e :: _ => some ⟨.pop .q (.reg .r14), 2⟩
  | 0x41 :: 0x5d :: _ => some ⟨.pop .q (.reg .r13), 2⟩
  | 0x41 :: 0x5c :: _ => some ⟨.pop .q (.reg .r12), 2⟩
  | 0x5d :: _ => some ⟨.pop .q (.reg .rbp), 1⟩
  | 0x5b :: _ => some ⟨.pop .q (.reg .rbx), 1⟩
  | 0xc3 :: _ => some ⟨.ret, 1⟩
  | _ => none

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
   ⟨.lea .q .rax (relative .r15 11016), 7⟩,
   ⟨.mov .q (.reg .rbp) (.reg .rdx), 3⟩,
   ⟨.bin .sub .q (.reg .rbp) (.reg .rax), 3⟩,
   ⟨.lea .q .r12 (relative .r15 5472), 7⟩,
   ⟨.mov .q (.mem (relative .r12 16)) (.imm 0), 9⟩,
   ⟨.mov .q (.mem (relative .r12 0)) (.imm 1304), 8⟩,
   ⟨.mov .q (.mem (relative .r12 8)) (.imm 24), 9⟩,
   ⟨.mov .b (.mem (relative .r12 24)) (.reg .rbx), 5⟩,
   ⟨.lea .q .rdi (relative .r12 25), 5⟩,
   ⟨.mov .q (.reg .rsi) (.reg .rbp), 3⟩,
   ⟨.mov .d (.reg .rdx) (.imm 192), 5⟩,
   ⟨.call (.rel (-9017)), 5⟩,
   ⟨.mov .q (.reg .rdi) (.reg .rax), 3⟩,
   ⟨.lea .q .rsi (relative .r15 11016), 7⟩,
   ⟨.mov .q (.reg .rdx) (.reg .rbp), 3⟩,
   ⟨.call (.rel (-9243)), 5⟩,
   ⟨.lea .q .rcx (relative .r12 24), 5⟩,
   ⟨.bin .sub .q (.reg .rax) (.reg .rcx), 3⟩,
   ⟨.mov .q (.mem (relative .r12 16)) (.reg .rax), 5⟩,
   ⟨.bin .add .q (.reg .rsp) (.imm 8), 4⟩,
   ⟨.pop .q (.reg .r15), 2⟩,
   ⟨.pop .q (.reg .r14), 2⟩,
   ⟨.pop .q (.reg .r13), 2⟩,
   ⟨.pop .q (.reg .r12), 2⟩,
   ⟨.pop .q (.reg .rbp), 1⟩,
   ⟨.pop .q (.reg .rbx), 1⟩,
   ⟨.ret, 1⟩]

def offsets : List Nat := [0, 1, 2, 4, 6, 8, 10, 14, 17, 20, 27, 30, 33, 40, 49, 57, 66, 71, 76, 79, 84, 89, 92, 99, 102, 107, 112, 115, 120, 124, 126, 128, 130, 132, 133, 134]

abbrev Site := Fin 36

def sitePC (base : Address) (i : Site) : Address := base + BitVec.ofNat 64 offsets[i.val]!
def instructionAt (i : Site) : Instr := instructions[i.val]!
def headerTarget (base : Address) : Address := base - 8928#64
def copyTarget (base : Address) : Address := base - 9136#64

def memoryImage (base : Address) (m : Mem) : List UInt8 :=
  (List.range Image.x86_64.length).map (fun i => UInt8.ofBitVec (m.read (base + BitVec.ofNat 64 i)))

def ImageLoaded (base : Address) (m : Mem) : Prop := memoryImage base m = Image.x86_64

def fetch (base : Address) (s : Cpu) : Option Instr :=
  let off := (s.rip - base).toNat
  if off < Image.x86_64.length then
    if off ∈ offsets then decode ((memoryImage base s.mem).drop off) else none
  else if (s.rip - headerTarget base).toNat < RLPHeader.X86_64.byteImage.length then
    RLPHeader.X86_64.fetch (headerTarget base) s
  else Copy.X86_64.fetch (copyTarget base) s

def scratch (s : Cpu) : Address := s.regs.rdi
def kind (s : Cpu) : Address := s.regs.rsi
def source (s : Cpu) : Address := scratch s + BitVec.ofNat 64 payloadOffset
def destination (s : Cpu) : Address := scratch s + BitVec.ofNat 64 messageOffset
def length (s : Cpu) : Address := s.regs.rdx - source s
def payload (s : Cpu) : List (BitVec 8) := Copy.X86_64.readBytes s.mem (source s) (length s).toNat
def encoded (s : Cpu) : List (BitVec 8) := reference (kind s) (payload s)
def input (s : Cpu) : Region := ⟨source s, (length s).toNat⟩
def output (s : Cpu) : Region :=
  ⟨destination s, fixedSize + 1 + (header (length s)).length + (length s).toNat⟩

-- The nested CALL owns its eight-byte return slot inside the exclusive frame.
def stack (s : Cpu) : Region := ⟨s.regs.rsp - 64#64, 64⟩
def returnSlot (s : Cpu) : Region := ⟨s.regs.rsp, 8⟩
def continuation (s : Cpu) : Address := s.mem.readSize .q s.regs.rsp

structure Access where
  pc : Address
  length : Nat
  read : Option (Address × Nat) := none
  write : Option (Address × Nat) := none

def observe (s : Cpu) (i : Instr) : Access :=
  let next := s.rip + BitVec.ofNat 64 i.len
  match i.op with
  | .push .q _ | .call (.rel _) => ⟨s.rip, i.len, none, some (s.regs.rsp - 8#64, 8)⟩
  | .pop .q _ | .ret => ⟨s.rip, i.len, some (s.regs.rsp, 8), none⟩
  | .mov width (.mem ea) _ => ⟨s.rip, i.len, none, some (ea.addr s next, width.bytes)⟩
  | .mov width (.reg _) (.mem ea) => ⟨s.rip, i.len, some (ea.addr s next, width.bytes), none⟩
  | .repstrop .rep .movs .b =>
    if s.regs.rcx = 0 then ⟨s.rip, i.len, none, none⟩
    else ⟨s.rip, i.len, some (s.regs.rsi, 1), some (s.regs.rdi, 1)⟩
  | _ => ⟨s.rip, i.len, none, none⟩

inductive Replay (base stop : Address) : Cpu → List Access → Cpu → Prop where
  | done (s : Cpu) : Replay base stop s [] s
  | next {s t : Cpu} {i : Instr} {xs : List Access}
      (live : s.ms = none) (inside : s.rip ≠ stop) (fetched : fetch base s = some i)
      (rest : Replay base stop (step i s) xs t) : Replay base stop s (observe s i :: xs) t

def callerCode (s : Cpu) : Region := ⟨s.rip, Image.x86_64.length⟩
def headerCode (s : Cpu) : Region := ⟨headerTarget s.rip, 70⟩
def copyCode (s : Cpu) : Region := ⟨copyTarget s.rip, Copy.Image.x86_64.length⟩
def code (s : Cpu) : List Region := [callerCode s, headerCode s, copyCode s]

abbrev Authority := RLPHeader.X86_64.Authority

/-- The scratch and exclusive stack frame use nonaliased ordinary RAM.
The payload, return slot and all three instruction images stay live. -/
structure Entry (authority : Authority) (s : Cpu) : Prop where
  running : s.ms = none
  callerImage : ImageLoaded s.rip s.mem
  headerImage : RLPHeader.X86_64.ImageLoaded (headerTarget s.rip) s.mem
  copyImage : Copy.X86_64.ImageLoaded (copyTarget s.rip) s.mem
  callerCodeValid : (callerCode s).Valid
  calleeBelow : 9136 ≤ s.rip.toNat
  stackLower : 64 ≤ s.regs.rsp.toNat
  stackAligned : s.regs.rsp.toNat % 16 = 8
  directionClear : s.flags.df = false
  returnSlotValid : (returnSlot s).Valid
  inputBound : (scratch s).toNat + payloadOffset + (length s).toNat < 2^64
  lengthFits : fits (length s).toNat
  codeExecutable : ∀ loan ∈ code s, ∀ a, loan.Contains a → authority.executable a
  inputReadable : ∀ a, (input s).Contains a → authority.readable a
  stackReadable : ∀ a, (stack s).Contains a → authority.readable a
  stackWritable : ∀ a, (stack s).Contains a → authority.writable a
  returnReadable : ∀ a, (returnSlot s).Contains a → authority.readable a
  outputWritable : ∀ a, (output s).Contains a → authority.writable a
  stackSeparate : ∀ loan ∈ code s ++ [input s, output s, returnSlot s], loan.Disjoint (stack s)
  outputSeparate : ∀ loan ∈ code s ++ [returnSlot s], loan.Disjoint (output s)
  returnCanonical : canonical (continuation s) = true
  callerCanonical : ∀ i < 135, canonical (s.rip + BitVec.ofNat 64 i) = true
  headerCanonical : ∀ i < 70, canonical (headerTarget s.rip + BitVec.ofNat 64 i) = true
  copyCanonical : ∀ i < Copy.Image.x86_64.length, canonical (copyTarget s.rip + BitVec.ofNat 64 i) = true
  returnStackCanonical : canonical (s.regs.rsp + 8#64) = true
  nestedStackCanonical : canonical (s.regs.rsp - 56#64) = true
  returnExecutable : authority.executable (continuation s)
  returnSeparate : ∀ loan ∈ code s, ¬loan.Contains (continuation s)

end Discv5.MsgFinish.X86_64
