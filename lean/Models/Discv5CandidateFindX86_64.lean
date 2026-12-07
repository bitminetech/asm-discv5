import Requirements.Discv5ByteEqualX86_64
import Models.Discv5CandidateFindImage
import Reference.Discv5CandidateFind
import Proofs.Baseline

namespace Discv5.CandidateFind.X86_64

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
  | 0x48 :: 0x89 :: 0xfb :: _ => some ⟨.mov .q (.reg .rbx) (.reg .rdi), 3⟩
  | 0x48 :: 0x89 :: 0xf5 :: _ => some ⟨.mov .q (.reg .rbp) (.reg .rsi), 3⟩
  | 0x45 :: 0x31 :: 0xe4 :: _ => some ⟨.bin .xor .d (.reg .r12) (.reg .r12), 3⟩
  | 0x4c :: 0x3b :: 0x63 :: 0x30 :: _ => some ⟨.bin .cmp .q (.reg .r12) (.mem (relative .rbx 48)), 4⟩
  | 0x73 :: 0x28 :: _ => some ⟨.jcc .ae 40, 2⟩
  | 0x4d :: 0x6b :: 0xec :: 0x70 :: _ => some ⟨.imulr .q .r13 (.reg .r12) (some 112), 4⟩
  | 0x4e :: 0x8d :: 0x6c :: 0x2b :: 0x38 :: _ => some ⟨.lea .q .r13 {base := some .rbx, index := some .r13, disp := 56}, 5⟩
  | 0x4c :: 0x89 :: 0xef :: _ => some ⟨.mov .q (.reg .rdi) (.reg .r13), 3⟩
  | 0x48 :: 0x89 :: 0xee :: _ => some ⟨.mov .q (.reg .rsi) (.reg .rbp), 3⟩
  | 0xba :: 0x20 :: 0x00 :: 0x00 :: 0x00 :: _ => some ⟨.mov .d (.reg .rdx) (.imm 32), 5⟩
  | 0xe8 :: a :: b :: c :: d :: _ => some ⟨.call (.rel (rel32 a b c d)), 5⟩
  | 0x48 :: 0x85 :: 0xc0 :: _ => some ⟨.bin .test .q (.reg .rax) (.reg .rax), 3⟩
  | 0x75 :: 0x05 :: _ => some ⟨.jcc .ne 5, 2⟩
  | 0x49 :: 0xff :: 0xc4 :: _ => some ⟨.un .inc .q (.reg .r12), 3⟩
  | 0xeb :: 0xd7 :: _ => some ⟨.jmp (.rel (-41)), 2⟩
  | 0x4c :: 0x89 :: 0xe8 :: _ => some ⟨.mov .q (.reg .rax) (.reg .r13), 3⟩
  | 0xeb :: 0x02 :: _ => some ⟨.jmp (.rel 2), 2⟩
  | 0x31 :: 0xc0 :: _ => some ⟨.bin .xor .d (.reg .rax) (.reg .rax), 2⟩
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
   ⟨.mov .q (.reg .rbx) (.reg .rdi), 3⟩,
   ⟨.mov .q (.reg .rbp) (.reg .rsi), 3⟩,
   ⟨.bin .xor .d (.reg .r12) (.reg .r12), 3⟩,
   ⟨.bin .cmp .q (.reg .r12) (.mem (relative .rbx 48)), 4⟩,
   ⟨.jcc .ae 40, 2⟩,
   ⟨.imulr .q .r13 (.reg .r12) (some 112), 4⟩,
   ⟨.lea .q .r13 {base := some .rbx, index := some .r13, disp := 56}, 5⟩,
   ⟨.mov .q (.reg .rdi) (.reg .r13), 3⟩,
   ⟨.mov .q (.reg .rsi) (.reg .rbp), 3⟩,
   ⟨.mov .d (.reg .rdx) (.imm 32), 5⟩,
   ⟨.call (.rel (-11126)), 5⟩,
   ⟨.bin .test .q (.reg .rax) (.reg .rax), 3⟩,
   ⟨.jcc .ne 5, 2⟩,
   ⟨.un .inc .q (.reg .r12), 3⟩,
   ⟨.jmp (.rel (-41)), 2⟩,
   ⟨.mov .q (.reg .rax) (.reg .r13), 3⟩,
   ⟨.jmp (.rel 2), 2⟩,
   ⟨.bin .xor .d (.reg .rax) (.reg .rax), 2⟩,
   ⟨.bin .add .q (.reg .rsp) (.imm 8), 4⟩,
   ⟨.pop .q (.reg .r15), 2⟩,
   ⟨.pop .q (.reg .r14), 2⟩,
   ⟨.pop .q (.reg .r13), 2⟩,
   ⟨.pop .q (.reg .r12), 2⟩,
   ⟨.pop .q (.reg .rbp), 1⟩,
   ⟨.pop .q (.reg .rbx), 1⟩,
   ⟨.ret, 1⟩]

def offsets : List Nat := [0, 1, 2, 4, 6, 8, 10, 14, 17, 20, 23, 27, 29, 33, 38, 41, 44, 49,
  54, 57, 59, 62, 64, 67, 69, 71, 75, 77, 79, 81, 83, 84, 85]

abbrev Site := Fin 33

def sitePC (base : Address) (i : Site) : Address := base + BitVec.ofNat 64 offsets[i.val]!
def instructionAt (i : Site) : Instr := instructions[i.val]!
def target (base : Address) : Address := base - 11072#64
def resume (base : Address) : Address := base + 54#64

def memoryImage (base : Address) (m : Mem) : List UInt8 :=
  (List.range Image.x86_64Bytes.length).map (fun i => UInt8.ofBitVec (m.read (base + BitVec.ofNat 64 i)))

def ImageLoaded (base : Address) (m : Mem) : Prop := memoryImage base m = Image.x86_64Bytes

def fetch (base : Address) (s : Cpu) : Option Instr :=
  let off := (s.rip - base).toNat
  if off < Image.x86_64Bytes.length then
    if off ∈ offsets then decode ((memoryImage base s.mem).drop off) else none
  else Discv5.Model.ByteEqual.X86_64.fetch (target base) s

open Discv5.Reference.CandidateFind

def lookup (s : Cpu) : Address := s.regs.rdi
def needle (s : Cpu) : Address := s.regs.rsi
def countAddress (s : Cpu) : Address := lookup s + BitVec.ofNat 64 countOffset
def count (s : Cpu) : Nat := (s.mem.readSize .q (countAddress s)).toNat
def slotData (s : Cpu) (i k : Nat) : BitVec 8 :=
  s.mem.read (slotAddress (lookup s) i + BitVec.ofNat 64 k)
def request (s : Cpu) (i : Nat) : BitVec 8 := s.mem.read (needle s + BitVec.ofNat 64 i)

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
  | .bin .cmp .q (.reg _) (.mem ea) => ⟨s.rip, i.len, some (ea.addr s next, 8), none⟩
  | .movx .zero .d .b _ (.mem ea) | .bin .cmp .b (.mem ea) (.imm _) |
    .bin .xor .b (.reg _) (.mem ea) => ⟨s.rip, i.len, some (ea.addr s next, 1), none⟩
  | _ => ⟨s.rip, i.len, none, none⟩

inductive Replay (base stop : Address) : Cpu → List Access → Cpu → Prop where
  | done (s : Cpu) : Replay base stop s [] s
  | next {s t : Cpu} {i : Instr} {xs : List Access}
      (live : s.ms = none) (inside : s.rip ≠ stop) (fetched : fetch base s = some i)
      (rest : Replay base stop (step i s) xs t) : Replay base stop s (observe s i :: xs) t

def callerCode (s : Cpu) : Region := ⟨s.rip, Image.x86_64Bytes.length⟩
def calleeCode (s : Cpu) : Region :=
  ⟨target s.rip, Discv5.Model.ByteEqual.Image.x86_64Bytes.length⟩
def needleLoan (s : Cpu) : Region := ⟨needle s, identifierSize⟩
def tableLoan (s : Cpu) : Region := ⟨lookup s, lookupSize⟩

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
  calleeBelow : 11072 ≤ s.rip.toNat
  separateCode : (calleeCode s).Disjoint (callerCode s)
  stackLower : 64 ≤ s.regs.rsp.toNat
  stackAligned : s.regs.rsp.toNat % 16 = 8
  directionClear : s.flags.df = false
  returnSlotValid : (returnSlot s).Valid
  needleValid : (needleLoan s).Valid
  tableValid : (tableLoan s).Valid
  countLimit : count s ≤ capacity
  callerExecutable : Executable authority.toAuthority (callerCode s)
  calleeExecutable : Executable authority.toAuthority (calleeCode s)
  needleReadable : Readable authority.toAuthority (needleLoan s)
  tableReadable : Readable authority.toAuthority (tableLoan s)
  stackReadable : Readable authority.toAuthority (stack s)
  stackWritable : ∀ addr, (stack s).Contains addr → authority.write addr
  returnReadable : Readable authority.toAuthority (returnSlot s)
  stackSeparate : ∀ addr, (stack s).Contains addr →
    ¬(callerCode s).Contains addr ∧ ¬(calleeCode s).Contains addr ∧
    ¬(needleLoan s).Contains addr ∧ ¬(tableLoan s).Contains addr ∧ ¬(returnSlot s).Contains addr
  returnCanonical : canonical (continuation s) = true
  returnExecutable : authority.exec (continuation s)
  returnSeparate : ¬(callerCode s).Contains (continuation s) ∧ ¬(calleeCode s).Contains (continuation s)

def Frame (s : Cpu) (m : Mem) : Prop :=
  ∀ p, ¬(stack s).Contains p → m.read p = s.mem.read p

def ambient (s : Cpu) : Cpu :=
  {s with
    regs := default
    rip := 0
    mem := default
    flags := {df := s.flags.df}
    oracle := {s.oracle with cursor := 0}}

def ABIFrame (initial final : Cpu) : Prop :=
  final.rip = continuation initial ∧ final.regs.rsp = initial.regs.rsp + 8#64 ∧ final.ms = none ∧
  Discv5.Requirements.ByteEqual.X86_64.SavedRegisters initial final

end Discv5.CandidateFind.X86_64
