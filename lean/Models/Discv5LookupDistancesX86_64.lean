import Models.Discv5BucketX86_64
import Reference.Discv5LookupDistances

namespace Discv5.LookupDistances.X86_64

open X86 Discv5.Baseline

def image : List UInt8 :=
  [0x53, 0x55, 0x41, 0x54, 0x41, 0x55, 0x41, 0x56, 0x41, 0x57,
   0x48, 0x83, 0xec, 0x08, 0xe8, 0x3d, 0xd3, 0xff, 0xff,
   0x48, 0x89, 0xc3, 0x48, 0x89, 0xc5, 0x41, 0xbc, 0x01, 0x00, 0x00, 0x00,
   0x41, 0xbd, 0x01, 0x00, 0x00, 0x00, 0x49, 0x83, 0xfc, 0x03, 0x73, 0x3f,
   0x4a, 0x8d, 0x04, 0x2b, 0x48, 0x3d, 0x00, 0x01, 0x00, 0x00, 0x77, 0x10,
   0x4c, 0x89, 0xe1, 0x48, 0xc1, 0xe1, 0x04, 0x48, 0xd3, 0xe0, 0x48, 0x09, 0xc5,
   0x49, 0xff, 0xc4, 0x49, 0x83, 0xfc, 0x03, 0x73, 0x1d, 0x48, 0x89, 0xd8,
   0x4c, 0x29, 0xe8, 0x7e, 0x10, 0x4c, 0x89, 0xe1, 0x48, 0xc1, 0xe1, 0x04,
   0x48, 0xd3, 0xe0, 0x48, 0x09, 0xc5, 0x49, 0xff, 0xc4, 0x49, 0xff, 0xc5, 0xeb, 0xbb,
   0x48, 0x89, 0xe8, 0x4c, 0x89, 0xe2, 0x48, 0x83, 0xc4, 0x08, 0x41, 0x5f,
   0x41, 0x5e, 0x41, 0x5d, 0x41, 0x5c, 0x5d, 0x5b, 0xc3]

private def rel8 (imm : UInt8) : Val := imm.toBitVec.signExtend 64
private def imm32 (a b c d : UInt8) : Operand :=
  .imm ((d.toBitVec ++ c.toBitVec ++ b.toBitVec ++ a.toBitVec).signExtend 64)

/-- Exact byte forms for the register-only caller body. The existing stack-frame
decoder covers the common pushes, direct call, stack adjustment and return. -/
def decode : List UInt8 → Option Instr
  | 0x48 :: 0x89 :: 0xc3 :: _ => some ⟨.mov .q (.reg .rbx) (.reg .rax), 3⟩
  | 0x48 :: 0x89 :: 0xc5 :: _ => some ⟨.mov .q (.reg .rbp) (.reg .rax), 3⟩
  | 0x41 :: 0xbc :: a :: b :: c :: d :: _ => some ⟨.mov .d (.reg .r12) (imm32 a b c d), 6⟩
  | 0x41 :: 0xbd :: a :: b :: c :: d :: _ => some ⟨.mov .d (.reg .r13) (imm32 a b c d), 6⟩
  | 0x49 :: 0x83 :: 0xfc :: n :: _ => some ⟨.bin .cmp .q (.reg .r12) (.imm (rel8 n)), 4⟩
  | 0x73 :: d :: _ => some ⟨.jcc .ae (rel8 d), 2⟩
  | 0x4a :: 0x8d :: 0x04 :: 0x2b :: _ => some ⟨.lea .q .rax {base := some .rbx, index := some .r13}, 4⟩
  | 0x48 :: 0x3d :: a :: b :: c :: d :: _ => some ⟨.bin .cmp .q (.reg .rax) (imm32 a b c d), 6⟩
  | 0x77 :: d :: _ => some ⟨.jcc .a (rel8 d), 2⟩
  | 0x4c :: 0x89 :: 0xe1 :: _ => some ⟨.mov .q (.reg .rcx) (.reg .r12), 3⟩
  | 0x48 :: 0xc1 :: 0xe1 :: n :: _ => some ⟨.shift .shl .q (.reg .rcx) (.imm8 n.toBitVec), 4⟩
  | 0x48 :: 0xd3 :: 0xe0 :: _ => some ⟨.shift .shl .q (.reg .rax) .cl, 3⟩
  | 0x48 :: 0x09 :: 0xc5 :: _ => some ⟨.bin .or .q (.reg .rbp) (.reg .rax), 3⟩
  | 0x49 :: 0xff :: 0xc4 :: _ => some ⟨.un .inc .q (.reg .r12), 3⟩
  | 0x48 :: 0x89 :: 0xd8 :: _ => some ⟨.mov .q (.reg .rax) (.reg .rbx), 3⟩
  | 0x4c :: 0x29 :: 0xe8 :: _ => some ⟨.bin .sub .q (.reg .rax) (.reg .r13), 3⟩
  | 0x7e :: d :: _ => some ⟨.jcc .le (rel8 d), 2⟩
  | 0x49 :: 0xff :: 0xc5 :: _ => some ⟨.un .inc .q (.reg .r13), 3⟩
  | 0xeb :: d :: _ => some ⟨.jmp (.rel (rel8 d)), 2⟩
  | 0x48 :: 0x89 :: 0xe8 :: _ => some ⟨.mov .q (.reg .rax) (.reg .rbp), 3⟩
  | 0x4c :: 0x89 :: 0xe2 :: _ => some ⟨.mov .q (.reg .rdx) (.reg .r12), 3⟩
  | bytes => Discv5.Bucket.X86_64.decode bytes

def offsets : List Nat :=
  [0, 1, 2, 4, 6, 8, 10, 14, 19, 22, 25, 31, 37, 41, 43, 47, 53, 55, 58, 62,
   65, 68, 71, 75, 77, 80, 83, 85, 88, 92, 95, 98, 101, 104, 106, 109, 112, 116,
   118, 120, 122, 124, 125, 126]

def instructions : List Instr :=
  [⟨.push .q (.reg .rbx), 1⟩, ⟨.push .q (.reg .rbp), 1⟩,
   ⟨.push .q (.reg .r12), 2⟩, ⟨.push .q (.reg .r13), 2⟩,
   ⟨.push .q (.reg .r14), 2⟩, ⟨.push .q (.reg .r15), 2⟩,
   ⟨.bin .sub .q (.reg .rsp) (.imm 8), 4⟩, ⟨.call (.rel (-11459)), 5⟩,
   ⟨.mov .q (.reg .rbx) (.reg .rax), 3⟩, ⟨.mov .q (.reg .rbp) (.reg .rax), 3⟩,
   ⟨.mov .d (.reg .r12) (.imm 1), 6⟩, ⟨.mov .d (.reg .r13) (.imm 1), 6⟩,
   ⟨.bin .cmp .q (.reg .r12) (.imm 3), 4⟩, ⟨.jcc .ae 63, 2⟩,
   ⟨.lea .q .rax {base := some .rbx, index := some .r13}, 4⟩,
   ⟨.bin .cmp .q (.reg .rax) (.imm 256), 6⟩, ⟨.jcc .a 16, 2⟩,
   ⟨.mov .q (.reg .rcx) (.reg .r12), 3⟩, ⟨.shift .shl .q (.reg .rcx) (.imm8 4), 4⟩,
   ⟨.shift .shl .q (.reg .rax) .cl, 3⟩, ⟨.bin .or .q (.reg .rbp) (.reg .rax), 3⟩,
   ⟨.un .inc .q (.reg .r12), 3⟩,
   ⟨.bin .cmp .q (.reg .r12) (.imm 3), 4⟩, ⟨.jcc .ae 29, 2⟩,
   ⟨.mov .q (.reg .rax) (.reg .rbx), 3⟩, ⟨.bin .sub .q (.reg .rax) (.reg .r13), 3⟩, ⟨.jcc .le 16, 2⟩,
   ⟨.mov .q (.reg .rcx) (.reg .r12), 3⟩, ⟨.shift .shl .q (.reg .rcx) (.imm8 4), 4⟩,
   ⟨.shift .shl .q (.reg .rax) .cl, 3⟩, ⟨.bin .or .q (.reg .rbp) (.reg .rax), 3⟩,
   ⟨.un .inc .q (.reg .r12), 3⟩, ⟨.un .inc .q (.reg .r13), 3⟩, ⟨.jmp (.rel (-69)), 2⟩,
   ⟨.mov .q (.reg .rax) (.reg .rbp), 3⟩, ⟨.mov .q (.reg .rdx) (.reg .r12), 3⟩,
   ⟨.bin .add .q (.reg .rsp) (.imm 8), 4⟩, ⟨.pop .q (.reg .r15), 2⟩,
   ⟨.pop .q (.reg .r14), 2⟩, ⟨.pop .q (.reg .r13), 2⟩, ⟨.pop .q (.reg .r12), 2⟩,
   ⟨.pop .q (.reg .rbp), 1⟩, ⟨.pop .q (.reg .rbx), 1⟩, ⟨.ret, 1⟩]

def calleeAddress (base : Address) : Address := base - 11440
def resume (base : Address) : Address := base + 19
def callerCode (s : Cpu) : Region := ⟨s.rip, image.length⟩
def calleeCode (s : Cpu) : Region := ⟨calleeAddress s.rip, Discv5.LogDistance.X86_64.byteImage.length⟩
def targetId (s : Cpu) : Region := ⟨s.regs.rdi, 32⟩
def remoteId (s : Cpu) : Region := ⟨s.regs.rsi, 32⟩
abbrev stack := Discv5.Bucket.X86_64.stack
abbrev returnSlot := Discv5.Bucket.X86_64.returnSlot
abbrev continuation := Discv5.Bucket.X86_64.continuation
abbrev Authority := Discv5.Bucket.X86_64.Authority
abbrev Access := Discv5.Bucket.X86_64.Access
abbrev observe := Discv5.Bucket.X86_64.observe

def memoryImage (base : Address) (m : Mem) : List UInt8 :=
  (List.range image.length).map fun i => UInt8.ofBitVec (m.read (base + BitVec.ofNat 64 i))

def ImageLoaded (base : Address) (m : Mem) : Prop := memoryImage base m = image

structure Entry (a : Authority) (s : Cpu) : Prop where
  running : s.ms = none
  callerImage : ImageLoaded s.rip s.mem
  calleeImage : Discv5.LogDistance.X86_64.ImageLoaded (calleeAddress s.rip) s.mem
  callerCodeValid : (callerCode s).Valid
  calleeCodeValid : (calleeCode s).Valid
  calleeBelow : 11440 ≤ s.rip.toNat
  separateCode : (calleeCode s).Disjoint (callerCode s)
  stackLower : 64 ≤ s.regs.rsp.toNat
  stackAligned : s.regs.rsp.toNat % 16 = 8
  returnSlotValid : (returnSlot s).Valid
  returnStackCanonical : canonical (s.regs.rsp + 8#64) = true
  directionClear : s.flags.df = false
  targetIdValid : (targetId s).Valid
  remoteIdValid : (remoteId s).Valid
  callerExecutable : ∀ addr, (callerCode s).Contains addr → a.executable addr
  calleeExecutable : ∀ addr, (calleeCode s).Contains addr → a.executable addr
  targetReadable : ∀ addr, (targetId s).Contains addr → a.readable addr
  remoteReadable : ∀ addr, (remoteId s).Contains addr → a.readable addr
  stackReadable : ∀ addr, (stack s).Contains addr → a.readable addr
  stackWritable : ∀ addr, (stack s).Contains addr → a.writable addr
  returnReadable : ∀ addr, (returnSlot s).Contains addr → a.readable addr
  stackSeparate : ∀ addr, (stack s).Contains addr → ¬(callerCode s).Contains addr ∧
    ¬(calleeCode s).Contains addr ∧ ¬(targetId s).Contains addr ∧ ¬(remoteId s).Contains addr ∧
    ¬(returnSlot s).Contains addr
  stackCanonical : canonical (s.regs.rsp - 56#64) = true
  calleeCanonical : canonical (calleeAddress s.rip) = true
  calleeLoopCanonical : canonical (calleeAddress s.rip + 7#64) = true
  calleeHitCanonical : canonical (calleeAddress s.rip + 40#64) = true
  resumeCanonical : canonical (resume s.rip) = true
  branchCanonical : ∀ off : Address, off ∈ [37, 71, 101, 106] → canonical (s.rip + off) = true
  returnCanonical : canonical (continuation s) = true
  returnExecutable : a.executable (continuation s)
  returnSeparate : ¬(callerCode s).Contains (continuation s) ∧
    ¬(calleeCode s).Contains (continuation s) ∧ ¬(stack s).Contains (continuation s)

def fetch (base : Address) (s : Cpu) : Option Instr :=
  let offset := (s.rip - base).toNat
  if offset < image.length then
    if offset ∈ offsets then decode ((memoryImage base s.mem).drop offset) else none
  else Discv5.LogDistance.X86_64.fetch (calleeAddress base) s

/-- Retire exact native instructions from the loaded caller or direct callee image. -/
inductive Replay (base stop : Address) : Cpu → List Access → Cpu → Prop where
  | done (s : Cpu) : Replay base stop s [] s
  | next {s t : Cpu} {i : Instr} {xs : List Access}
      (live : s.ms = none) (inside : s.rip ≠ stop) (fetched : fetch base s = some i)
      (rest : Replay base stop (step i s) xs t) : Replay base stop s (observe s i :: xs) t

end Discv5.LookupDistances.X86_64
