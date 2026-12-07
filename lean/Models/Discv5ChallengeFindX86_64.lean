import Requirements.Discv5ByteEqualX86_64
import Models.Discv5ChallengeFindImage
import Reference.Discv5ChallengeFind
import Proofs.Baseline

namespace Discv5.ChallengeFind.X86_64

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
  | 0x48 :: 0x83 :: 0xec :: 0x18 :: _ => some ⟨.bin .sub .q (.reg .rsp) (.imm 24), 4⟩
  | 0x49 :: 0x89 :: 0xff :: _ => some ⟨.mov .q (.reg .r15) (.reg .rdi), 3⟩
  | 0x48 :: 0x89 :: 0xf3 :: _ => some ⟨.mov .q (.reg .rbx) (.reg .rsi), 3⟩
  | 0x48 :: 0x89 :: 0xd5 :: _ => some ⟨.mov .q (.reg .rbp) (.reg .rdx), 3⟩
  | 0x48 :: 0x89 :: 0x0c :: 0x24 :: _ => some ⟨.mov .q (.mem (relative .rsp 0)) (.reg .rcx), 4⟩
  | 0x49 :: 0x8b :: 0x47 :: 0x18 :: _ => some ⟨.mov .q (.reg .rax) (.mem (relative .r15 24)), 4⟩
  | 0x48 :: 0xff :: 0xc0 :: _ => some ⟨.un .inc .q (.reg .rax), 3⟩
  | 0x48 :: 0x89 :: 0x44 :: 0x24 :: 0x08 :: _ => some ⟨.mov .q (.mem (relative .rsp 8)) (.reg .rax), 5⟩
  | 0x4d :: 0x8b :: 0x67 :: 0x08 :: _ => some ⟨.mov .q (.reg .r12) (.mem (relative .r15 8)), 4⟩
  | 0x49 :: 0x81 :: 0xc4 :: 0xb0 :: 0x7d :: 0x03 :: 0x00 :: _ => some ⟨.bin .add .q (.reg .r12) (.imm 0x37db0), 7⟩
  | 0x45 :: 0x31 :: 0xf6 :: _ => some ⟨.bin .xor .d (.reg .r14) (.reg .r14), 3⟩
  | 0x41 :: 0xbd :: 0x20 :: 0x00 :: 0x00 :: 0x00 :: _ => some ⟨.mov .d (.reg .r13) (.imm 32), 6⟩
  | 0x49 :: 0x8b :: 0x44 :: 0x24 :: 0x40 :: _ => some ⟨.mov .q (.reg .rax) (.mem (relative .r12 64)), 5⟩
  | 0x48 :: 0x85 :: 0xc0 :: _ => some ⟨.bin .test .q (.reg .rax) (.reg .rax), 3⟩
  | 0x74 :: d :: _ => some ⟨.jcc .e (d.toBitVec.signExtend 64), 2⟩
  | 0x48 :: 0x05 :: 0xe8 :: 0x03 :: 0x00 :: 0x00 :: _ => some ⟨.bin .add .q (.reg .rax) (.imm 1000), 6⟩
  | 0x48 :: 0x3b :: 0x44 :: 0x24 :: 0x08 :: _ => some ⟨.bin .cmp .q (.reg .rax) (.mem (relative .rsp 8)), 5⟩
  | 0x77 :: d :: _ => some ⟨.jcc .a (d.toBitVec.signExtend 64), 2⟩
  | 0x49 :: 0xc7 :: 0x44 :: 0x24 :: 0x40 :: 0x00 :: 0x00 :: 0x00 :: 0x00 :: _ => some ⟨.mov .q (.mem (relative .r12 64)) (.imm 0), 9⟩
  | 0xeb :: d :: _ => some ⟨.jmp (.rel (d.toBitVec.signExtend 64)), 2⟩
  | 0x4c :: 0x89 :: 0xe7 :: _ => some ⟨.mov .q (.reg .rdi) (.reg .r12), 3⟩
  | 0x48 :: 0x89 :: 0xde :: _ => some ⟨.mov .q (.reg .rsi) (.reg .rbx), 3⟩
  | 0xba :: 0x20 :: 0x00 :: 0x00 :: 0x00 :: _ => some ⟨.mov .d (.reg .rdx) (.imm 32), 5⟩
  | 0xe8 :: a :: b :: c :: d :: _ => some ⟨.call (.rel (rel32 a b c d)), 5⟩
  | 0x49 :: 0x8d :: 0x7c :: 0x24 :: 0x20 :: _ => some ⟨.lea .q .rdi (relative .r12 32), 5⟩
  | 0x48 :: 0x89 :: 0xee :: _ => some ⟨.mov .q (.reg .rsi) (.reg .rbp), 3⟩
  | 0x4c :: 0x89 :: 0xe0 :: _ => some ⟨.mov .q (.reg .rax) (.reg .r12), 3⟩
  | 0x4d :: 0x85 :: 0xf6 :: _ => some ⟨.bin .test .q (.reg .r14) (.reg .r14), 3⟩
  | 0x49 :: 0x8b :: 0x4e :: 0x40 :: _ => some ⟨.mov .q (.reg .rcx) (.mem (relative .r14 64)), 4⟩
  | 0x48 :: 0x85 :: 0xc9 :: _ => some ⟨.bin .test .q (.reg .rcx) (.reg .rcx), 3⟩
  | 0x49 :: 0x39 :: 0x4c :: 0x24 :: 0x40 :: _ => some ⟨.bin .cmp .q (.mem (relative .r12 64)) (.reg .rcx), 5⟩
  | 0x73 :: d :: _ => some ⟨.jcc .ae (d.toBitVec.signExtend 64), 2⟩
  | 0x4d :: 0x89 :: 0xe6 :: _ => some ⟨.mov .q (.reg .r14) (.reg .r12), 3⟩
  | 0x49 :: 0x83 :: 0x7e :: 0x40 :: 0x00 :: _ => some ⟨.bin .cmp .q (.mem (relative .r14 64)) (.imm 0), 5⟩
  | 0x49 :: 0x81 :: 0xc4 :: 0x88 :: 0x00 :: 0x00 :: 0x00 :: _ => some ⟨.bin .add .q (.reg .r12) (.imm 136), 7⟩
  | 0x49 :: 0xff :: 0xcd :: _ => some ⟨.un .dec .q (.reg .r13), 3⟩
  | 0x0f :: 0x85 :: a :: b :: c :: d :: _ => some ⟨.jcc .ne (rel32 a b c d), 6⟩
  | 0x31 :: 0xc0 :: _ => some ⟨.bin .xor .d (.reg .rax) (.reg .rax), 2⟩
  | 0x48 :: 0x83 :: 0x3c :: 0x24 :: 0x00 :: _ => some ⟨.bin .cmp .q (.mem (relative .rsp 0)) (.imm 0), 5⟩
  | 0x4c :: 0x89 :: 0xf0 :: _ => some ⟨.mov .q (.reg .rax) (.reg .r14), 3⟩
  | 0x48 :: 0x83 :: 0xc4 :: 0x18 :: _ => some ⟨.bin .add .q (.reg .rsp) (.imm 24), 4⟩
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
   ⟨.bin .sub .q (.reg .rsp) (.imm 24), 4⟩,
   ⟨.mov .q (.reg .r15) (.reg .rdi), 3⟩,
   ⟨.mov .q (.reg .rbx) (.reg .rsi), 3⟩,
   ⟨.mov .q (.reg .rbp) (.reg .rdx), 3⟩,
   ⟨.mov .q (.mem (relative .rsp 0)) (.reg .rcx), 4⟩,
   ⟨.mov .q (.reg .rax) (.mem (relative .r15 24)), 4⟩,
   ⟨.un .inc .q (.reg .rax), 3⟩,
   ⟨.mov .q (.mem (relative .rsp 8)) (.reg .rax), 5⟩,
   ⟨.mov .q (.reg .r12) (.mem (relative .r15 8)), 4⟩,
   ⟨.bin .add .q (.reg .r12) (.imm 0x37db0), 7⟩,
   ⟨.bin .xor .d (.reg .r14) (.reg .r14), 3⟩,
   ⟨.mov .d (.reg .r13) (.imm 32), 6⟩,
   ⟨.mov .q (.reg .rax) (.mem (relative .r12 64)), 5⟩,
   ⟨.bin .test .q (.reg .rax) (.reg .rax), 3⟩,
   ⟨.jcc .e 99, 2⟩,
   ⟨.bin .add .q (.reg .rax) (.imm 1000), 6⟩,
   ⟨.bin .cmp .q (.reg .rax) (.mem (relative .rsp 8)), 5⟩,
   ⟨.jcc .a 11, 2⟩,
   ⟨.mov .q (.mem (relative .r12 64)) (.imm 0), 9⟩,
   ⟨.jmp (.rel 75), 2⟩,
   ⟨.mov .q (.reg .rdi) (.reg .r12), 3⟩,
   ⟨.mov .q (.reg .rsi) (.reg .rbx), 3⟩,
   ⟨.mov .d (.reg .rdx) (.imm 32), 5⟩,
   ⟨.call (.rel (-7245)), 5⟩,
   ⟨.bin .test .q (.reg .rax) (.reg .rax), 3⟩,
   ⟨.jcc .e 28, 2⟩,
   ⟨.lea .q .rdi (relative .r12 32), 5⟩,
   ⟨.mov .q (.reg .rsi) (.reg .rbp), 3⟩,
   ⟨.mov .d (.reg .rdx) (.imm 32), 5⟩,
   ⟨.call (.rel (-7268)), 5⟩,
   ⟨.bin .test .q (.reg .rax) (.reg .rax), 3⟩,
   ⟨.jcc .e 5, 2⟩,
   ⟨.mov .q (.reg .rax) (.reg .r12), 3⟩,
   ⟨.jmp (.rel 69), 2⟩,
   ⟨.bin .test .q (.reg .r14) (.reg .r14), 3⟩,
   ⟨.jcc .e 16, 2⟩,
   ⟨.mov .q (.reg .rcx) (.mem (relative .r14 64)), 4⟩,
   ⟨.bin .test .q (.reg .rcx) (.reg .rcx), 3⟩,
   ⟨.jcc .e 27, 2⟩,
   ⟨.bin .cmp .q (.mem (relative .r12 64)) (.reg .rcx), 5⟩,
   ⟨.jcc .ae 20, 2⟩,
   ⟨.mov .q (.reg .r14) (.reg .r12), 3⟩,
   ⟨.jmp (.rel 15), 2⟩,
   ⟨.bin .test .q (.reg .r14) (.reg .r14), 3⟩,
   ⟨.jcc .e 7, 2⟩,
   ⟨.bin .cmp .q (.mem (relative .r14 64)) (.imm 0), 5⟩,
   ⟨.jcc .e 3, 2⟩,
   ⟨.mov .q (.reg .r14) (.reg .r12), 3⟩,
   ⟨.bin .add .q (.reg .r12) (.imm 136), 7⟩,
   ⟨.un .dec .q (.reg .r13), 3⟩,
   ⟨.jcc .ne (-140), 6⟩,
   ⟨.bin .xor .d (.reg .rax) (.reg .rax), 2⟩,
   ⟨.bin .cmp .q (.mem (relative .rsp 0)) (.imm 0), 5⟩,
   ⟨.jcc .e 3, 2⟩,
   ⟨.mov .q (.reg .rax) (.reg .r14), 3⟩,
   ⟨.bin .add .q (.reg .rsp) (.imm 24), 4⟩,
   ⟨.pop .q (.reg .r15), 2⟩,
   ⟨.pop .q (.reg .r14), 2⟩,
   ⟨.pop .q (.reg .r13), 2⟩,
   ⟨.pop .q (.reg .r12), 2⟩,
   ⟨.pop .q (.reg .rbp), 1⟩,
   ⟨.pop .q (.reg .rbx), 1⟩,
   ⟨.ret, 1⟩]

def offsets : List Nat := [0, 1, 2, 4, 6, 8, 10, 14, 17, 20, 23, 27, 31, 34, 39, 43, 50, 53, 59, 64, 67, 69, 75, 80, 82, 91, 93, 96, 99, 104, 109, 112, 114, 119, 122, 127, 132, 135, 137, 140, 142, 145, 147, 151, 154, 156, 161, 163, 166, 168, 171, 173, 178, 180, 183, 190, 193, 199, 201, 206, 208, 211, 215, 217, 219, 221, 223, 224, 225]

abbrev Site := Fin 69

def sitePC (base : Address) (i : Site) : Address := base + BitVec.ofNat 64 offsets[i.val]!
def instructionAt (i : Site) : Instr := instructions[i.val]!
def target (base : Address) : Address := base - 7136#64
def compareSite (ep : Bool) : Site := if ep then 35 else 29
def afterCompare (ep : Bool) : Site := if ep then 36 else 30
def resume (base : Address) (ep : Bool) : Address := sitePC base (afterCompare ep)
def displacement (ep : Bool) : Address := if ep then -7268#64 else -7245#64
def fieldOffset (ep : Bool) : Address := if ep then 32#64 else 0#64

def memoryImage (base : Address) (m : Mem) : List UInt8 :=
  (List.range Image.x86_64.length).map (fun i => UInt8.ofBitVec (m.read (base + BitVec.ofNat 64 i)))

def ImageLoaded (base : Address) (m : Mem) : Prop := memoryImage base m = Image.x86_64

def fetch (base : Address) (s : Cpu) : Option Instr :=
  let off := (s.rip - base).toNat
  if off < Image.x86_64.length then
    if off ∈ offsets then decode ((memoryImage base s.mem).drop off) else none
  else Discv5.Model.ByteEqual.X86_64.fetch (target base) s

def clockAddress (s : Cpu) : Address := s.regs.rdi + 24#64
def clock (s : Cpu) : Address := s.mem.readSize .q (clockAddress s)
def any (s : Cpu) : Address := s.regs.rcx
def context (s : Cpu) : Address := s.regs.rdi + 8#64
def needle (s : Cpu) : Address := s.regs.rsi
def endpoint (s : Cpu) : Address := s.regs.rdx
def peer (s : Cpu) (ep : Bool) : Address := if ep then endpoint s else needle s
def table (s : Cpu) : Address := s.mem.readSize .q (context s) + BitVec.ofNat 64 challengesOffset
def slotAddress (base : Address) (i : Nat) : Address := base + BitVec.ofNat 64 (i * slotSize)
def occupied (m : Mem) (slot : Address) : Bool := m.readSize .q (slot + 64#64) != 0#64
def slotData (s : Cpu) (i : Nat) : Slot :=
  let p := slotAddress (table s) i
  ⟨s.mem.readSize .q (p + 64#64), (fun k => s.mem.read (p + 0#64 + BitVec.ofNat 64 k)),
     fun k => s.mem.read (p + 32#64 + BitVec.ofNat 64 k)⟩
def request (s : Cpu) (i : Nat) : BitVec 8 := s.mem.read (needle s + BitVec.ofNat 64 i)

def endpointBytes (s : Cpu) (i : Nat) : BitVec 8 := s.mem.read (endpoint s + BitVec.ofNat 64 i)
def inputBytes (s : Cpu) (ep : Bool) : Nat → BitVec 8 := if ep then endpointBytes s else request s

-- The nested CALL owns its eight-byte return slot inside the exclusive frame.
def stack (s : Cpu) : Region := ⟨s.regs.rsp - 80#64, 80⟩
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
  | .mov .q (.mem ea) _ => ⟨s.rip, i.len, none, some (ea.addr s next, 8)⟩
  | .mov .q (.reg _) (.mem ea) | .bin .cmp .q (.mem ea) _
  | .bin .cmp .q _ (.mem ea) => ⟨s.rip, i.len, some (ea.addr s next, 8), none⟩
  | .movx .zero .d .b _ (.mem ea) | .bin .cmp .b (.mem ea) (.imm _) |
    .bin .xor .b (.reg _) (.mem ea) => ⟨s.rip, i.len, some (ea.addr s next, 1), none⟩
  | _ => ⟨s.rip, i.len, none, none⟩

inductive Replay (base stop : Address) : Cpu → List Access → Cpu → Prop where
  | done (s : Cpu) : Replay base stop s [] s
  | next {s t : Cpu} {i : Instr} {xs : List Access}
      (live : s.ms = none) (inside : s.rip ≠ stop) (fetched : fetch base s = some i)
      (rest : Replay base stop (step i s) xs t) : Replay base stop s (observe s i :: xs) t

def callerCode (s : Cpu) : Region := ⟨s.rip, Image.x86_64.length⟩
def calleeCode (s : Cpu) : Region :=
  ⟨target s.rip, Discv5.Model.ByteEqual.Image.x86_64Bytes.length⟩
def contextLoan (s : Cpu) : Region := ⟨context s, 8⟩
def needleLoan (s : Cpu) : Region := ⟨needle s, 32⟩
def endpointLoan (s : Cpu) : Region := ⟨endpoint s, 32⟩
def tableLoan (s : Cpu) : Region := ⟨table s, slotCount * slotSize⟩
def clockLoan (s : Cpu) : Region := ⟨clockAddress s, 8⟩
def sentAddress (s : Cpu) (i : Nat) : Address := slotAddress (table s) i + 64#64
def sentLoan (s : Cpu) (i : Nat) : Region := ⟨sentAddress s i, 8⟩
def clearSent (s : Cpu) (m : Mem) (i : Nat) : Mem := m.writeSize .q (sentAddress s i) 0

structure Authority extends Discv5.Requirements.ByteEqual.X86_64.Authority where
  write : Address → Prop

abbrev Readable := Discv5.Requirements.ByteEqual.X86_64.Readable
abbrev Executable := Discv5.Requirements.ByteEqual.X86_64.Executable

structure Entry (authority : Authority) (s : Cpu) : Prop where
  running : s.ms = none
  callerImage : ImageLoaded s.rip s.mem
  calleeImage : Discv5.Model.ByteEqual.X86_64.ImageLoaded (target s.rip) s.mem
  callerCodeValid : (callerCode s).Valid
  calleeCodeValid : (calleeCode s).Valid
  calleeBelow : 7136 ≤ s.rip.toNat
  separateCode : (calleeCode s).Disjoint (callerCode s)
  stackLower : 80 ≤ s.regs.rsp.toNat
  stackAligned : s.regs.rsp.toNat % 16 = 8
  directionClear : s.flags.df = false
  returnSlotValid : (returnSlot s).Valid
  contextValid : s.regs.rdi.toNat + 32 ≤ 2^64
  needleValid : (needleLoan s).Valid
  endpointValid : (endpointLoan s).Valid
  tableValid : (s.mem.readSize .q (context s)).toNat + challengesOffset + slotCount * slotSize ≤ 2^64
  callerExecutable : Executable authority.toAuthority (callerCode s)
  calleeExecutable : Executable authority.toAuthority (calleeCode s)
  clockReadable : Readable authority.toAuthority (clockLoan s)
  contextReadable : Readable authority.toAuthority (contextLoan s)
  needleReadable : Readable authority.toAuthority (needleLoan s)
  endpointReadable : Readable authority.toAuthority (endpointLoan s)
  tableReadable : Readable authority.toAuthority (tableLoan s)
  sentWritable : ∀ i < slotCount, ∀ a, (sentLoan s i).Contains a → authority.write a
  sentSeparate : ∀ i < slotCount, ∀ a, (sentLoan s i).Contains a →
    ¬(callerCode s).Contains a ∧ ¬(calleeCode s).Contains a ∧ ¬(contextLoan s).Contains a ∧
    ¬(needleLoan s).Contains a ∧ ¬(endpointLoan s).Contains a ∧ ¬(clockLoan s).Contains a ∧ ¬(returnSlot s).Contains a
  tableNonzero : table s ≠ 0#64
  stackReadable : Readable authority.toAuthority (stack s)
  stackWritable : ∀ addr, (stack s).Contains addr → authority.write addr
  returnReadable : Readable authority.toAuthority (returnSlot s)
  stackSeparate : ∀ addr, (stack s).Contains addr →
    ¬(callerCode s).Contains addr ∧ ¬(calleeCode s).Contains addr ∧ ¬(contextLoan s).Contains addr ∧
    ¬(needleLoan s).Contains addr ∧ ¬(tableLoan s).Contains addr ∧ ¬(returnSlot s).Contains addr ∧ ¬(endpointLoan s).Contains addr ∧ ¬(clockLoan s).Contains addr
  returnCanonical : canonical (continuation s) = true
  returnExecutable : authority.exec (continuation s)
  returnSeparate : ¬(callerCode s).Contains (continuation s) ∧ ¬(calleeCode s).Contains (continuation s)

end Discv5.ChallengeFind.X86_64
