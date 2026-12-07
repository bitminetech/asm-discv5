import Requirements.Discv5LogDistanceX86_64
import Reference.Discv5Bucket

namespace Discv5.Bucket.X86_64

open X86 Discv5.Baseline

def image : List UInt8 :=
  [0x53, 0x55, 0x41, 0x54, 0x41, 0x55, 0x41, 0x56, 0x41, 0x57,
   0x48, 0x83, 0xec, 0x08, 0x48, 0x83, 0xc7, 0x48, 0xe8, 0x49, 0xe2, 0xff, 0xff,
   0x31, 0xc9, 0x48, 0x2d, 0xf0, 0x00, 0x00, 0x00, 0x48, 0x0f, 0x46, 0xc1,
   0x48, 0x83, 0xc4, 0x08, 0x41, 0x5f, 0x41, 0x5e, 0x41, 0x5d, 0x41, 0x5c, 0x5d, 0x5b, 0xc3]

private def signed32 (a b c d : UInt8) : Val :=
  (d.toBitVec ++ c.toBitVec ++ b.toBitVec ++ a.toBitVec).signExtend 64

private def signed8 (a : UInt8) : Operand := .imm (a.toBitVec.signExtend 64)

def decode : List UInt8 → Option Instr
  | 0x53 :: _ => some ⟨.push .q (.reg .rbx), 1⟩
  | 0x55 :: _ => some ⟨.push .q (.reg .rbp), 1⟩
  | 0x41 :: 0x54 :: _ => some ⟨.push .q (.reg .r12), 2⟩
  | 0x41 :: 0x55 :: _ => some ⟨.push .q (.reg .r13), 2⟩
  | 0x41 :: 0x56 :: _ => some ⟨.push .q (.reg .r14), 2⟩
  | 0x41 :: 0x57 :: _ => some ⟨.push .q (.reg .r15), 2⟩
  | 0x48 :: 0x83 :: 0xec :: n :: _ => some ⟨.bin .sub .q (.reg .rsp) (signed8 n), 4⟩
  | 0x48 :: 0x83 :: 0xc7 :: n :: _ => some ⟨.bin .add .q (.reg .rdi) (signed8 n), 4⟩
  | 0xe8 :: a :: b :: c :: d :: _ => some ⟨.call (.rel (signed32 a b c d)), 5⟩
  | 0x31 :: 0xc9 :: _ => some ⟨.bin .xor .d (.reg .rcx) (.reg .rcx), 2⟩
  | 0x48 :: 0x2d :: a :: b :: c :: d :: _ => some ⟨.bin .sub .q (.reg .rax) (.imm (signed32 a b c d)), 6⟩
  | 0x48 :: 0x0f :: 0x46 :: 0xc1 :: _ => some ⟨.cmov .be .q .rax (.reg .rcx), 4⟩
  | 0x48 :: 0x83 :: 0xc4 :: n :: _ => some ⟨.bin .add .q (.reg .rsp) (signed8 n), 4⟩
  | 0x41 :: 0x5f :: _ => some ⟨.pop .q (.reg .r15), 2⟩
  | 0x41 :: 0x5e :: _ => some ⟨.pop .q (.reg .r14), 2⟩
  | 0x41 :: 0x5d :: _ => some ⟨.pop .q (.reg .r13), 2⟩
  | 0x41 :: 0x5c :: _ => some ⟨.pop .q (.reg .r12), 2⟩
  | 0x5d :: _ => some ⟨.pop .q (.reg .rbp), 1⟩
  | 0x5b :: _ => some ⟨.pop .q (.reg .rbx), 1⟩
  | 0xc3 :: _ => some ⟨.ret, 1⟩
  | _ => none

def callDisplacement : Val := 0xffffffffffffe249#64

def instructions : List Instr :=
  [⟨.push .q (.reg .rbx), 1⟩, ⟨.push .q (.reg .rbp), 1⟩,
   ⟨.push .q (.reg .r12), 2⟩, ⟨.push .q (.reg .r13), 2⟩,
   ⟨.push .q (.reg .r14), 2⟩, ⟨.push .q (.reg .r15), 2⟩,
   ⟨.bin .sub .q (.reg .rsp) (.imm 8), 4⟩, ⟨.bin .add .q (.reg .rdi) (.imm 72), 4⟩,
   ⟨.call (.rel callDisplacement), 5⟩, ⟨.bin .xor .d (.reg .rcx) (.reg .rcx), 2⟩,
   ⟨.bin .sub .q (.reg .rax) (.imm 240), 6⟩, ⟨.cmov .be .q .rax (.reg .rcx), 4⟩,
   ⟨.bin .add .q (.reg .rsp) (.imm 8), 4⟩, ⟨.pop .q (.reg .r15), 2⟩,
   ⟨.pop .q (.reg .r14), 2⟩, ⟨.pop .q (.reg .r13), 2⟩, ⟨.pop .q (.reg .r12), 2⟩,
   ⟨.pop .q (.reg .rbp), 1⟩, ⟨.pop .q (.reg .rbx), 1⟩, ⟨.ret, 1⟩]

def offsets : List Nat := [0, 1, 2, 4, 6, 8, 10, 14, 18, 23, 25, 31, 35, 39, 41, 43, 45, 47, 48, 49]

def memoryImage (base : Address) (m : Mem) : List UInt8 :=
  (List.range image.length).map fun i => UInt8.ofBitVec (m.read (base + BitVec.ofNat 64 i))

def ImageLoaded (base : Address) (m : Mem) : Prop := memoryImage base m = image

def target (base : Address) : Address := base - 7584#64
def resume (base : Address) : Address := base + 23#64
def callerCode (s : Cpu) : Region := ⟨s.rip, image.length⟩
def calleeCode (s : Cpu) : Region := ⟨target s.rip, Discv5.LogDistance.X86_64.byteImage.length⟩
def stack (s : Cpu) : Region := ⟨s.regs.rsp - 64#64, 64⟩
def returnSlot (s : Cpu) : Region := ⟨s.regs.rsp, 8⟩
def localId (s : Cpu) : Region := ⟨s.regs.rdi + 72#64, 32⟩
def candidateId (s : Cpu) : Region := ⟨s.regs.rsi, 32⟩
def continuation (s : Cpu) : Address := s.mem.readSize .q s.regs.rsp

structure Authority extends Discv5.LogDistance.X86_64.Authority where
  writable : Address → Prop

structure Entry (a : Authority) (s : Cpu) : Prop where
  running : s.ms = none
  callerImage : ImageLoaded s.rip s.mem
  calleeImage : Discv5.LogDistance.X86_64.ImageLoaded (target s.rip) s.mem
  callerCodeValid : (callerCode s).Valid
  calleeCodeValid : (calleeCode s).Valid
  calleeBelow : 7584 ≤ s.rip.toNat
  separateCode : (calleeCode s).Disjoint (callerCode s)
  stackLower : 64 ≤ s.regs.rsp.toNat
  stackAligned : s.regs.rsp.toNat % 16 = 8
  returnSlotValid : (returnSlot s).Valid
  returnStackCanonical : canonical (s.regs.rsp + 8#64) = true
  directionClear : s.flags.df = false
  statePrefixValid : s.regs.rdi.toNat + 104 ≤ 2^64
  localIdValid : (localId s).Valid
  candidateIdValid : (candidateId s).Valid
  callerExecutable : ∀ addr, (callerCode s).Contains addr → a.executable addr
  calleeExecutable : ∀ addr, (calleeCode s).Contains addr → a.executable addr
  localReadable : ∀ addr, (localId s).Contains addr → a.readable addr
  candidateReadable : ∀ addr, (candidateId s).Contains addr → a.readable addr
  stackReadable : ∀ addr, (stack s).Contains addr → a.readable addr
  stackWritable : ∀ addr, (stack s).Contains addr → a.writable addr
  returnReadable : ∀ addr, (returnSlot s).Contains addr → a.readable addr
  stackSeparate : ∀ addr, (stack s).Contains addr → ¬(callerCode s).Contains addr ∧
    ¬(calleeCode s).Contains addr ∧ ¬(localId s).Contains addr ∧ ¬(candidateId s).Contains addr ∧
    ¬(returnSlot s).Contains addr
  stackCanonical : canonical (s.regs.rsp - 56#64) = true
  calleeCanonical : canonical (target s.rip) = true
  calleeLoopCanonical : canonical (target s.rip + 7#64) = true
  calleeHitCanonical : canonical (target s.rip + 40#64) = true
  resumeCanonical : canonical (resume s.rip) = true
  returnCanonical : canonical (continuation s) = true
  returnExecutable : a.executable (continuation s)
  returnSeparate : ¬(callerCode s).Contains (continuation s) ∧
    ¬(calleeCode s).Contains (continuation s) ∧ ¬(stack s).Contains (continuation s)

structure Access where
  pc : Address
  read : Option (Address × Nat) := none
  write : Option (Address × Nat) := none

def observe (s : Cpu) (i : Instr) : Access :=
  match i.op with
  | .push .q _ | .call (.rel _) => ⟨s.rip, none, some (s.regs.rsp - 8#64, 8)⟩
  | .pop .q _ | .ret => ⟨s.rip, some (s.regs.rsp, 8), none⟩
  | .mov .q (.reg .rdx _) (.mem ea) | .bin .xor .q (.reg .rdx _) (.mem ea) =>
      ⟨s.rip, some (ea.addr s (s.rip + BitVec.ofNat 64 i.len), 8), none⟩
  | _ => ⟨s.rip, none, none⟩

def fetch (base : Address) (s : Cpu) : Option Instr :=
  let offset := (s.rip - base).toNat
  if offset < image.length then
    if offset ∈ offsets then decode ((memoryImage base s.mem).drop offset) else none
  else Discv5.LogDistance.X86_64.fetch (target base) s

inductive Replay (base stop : Address) : Cpu → List Access → Cpu → Prop where
  | done (s : Cpu) : Replay base stop s [] s
  | next {s t : Cpu} {i : Instr} {xs : List Access}
      (live : s.ms = none) (inside : s.rip ≠ stop) (fetched : fetch base s = some i)
      (rest : Replay base stop (step i s) xs t) : Replay base stop s (observe s i :: xs) t

end Discv5.Bucket.X86_64
