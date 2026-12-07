import Models.Discv5BucketX86_64
import Requirements.Discv5ZeroX86_64
import Reference.Discv5Action

namespace Discv5.Action.X86_64

open X86 Discv5.Baseline

def image : List UInt8 :=
  [0x53, 0x55, 0x41, 0x54, 0x41, 0x55, 0x41, 0x56, 0x41, 0x57, 0x48, 0x83, 0xec, 0x08, 0x49,
   0x89, 0xff, 0x48, 0x89, 0xf3, 0x48, 0x89, 0xd5, 0x4d, 0x8b, 0x67, 0x10, 0x49, 0x8b, 0x4c,
   0x24, 0x10, 0x49, 0x8b, 0x14, 0x24, 0x48, 0x83, 0xea, 0x18, 0x48, 0x29, 0xca, 0x31, 0xc0,
   0x48, 0x39, 0xea, 0x72, 0x23, 0x4d, 0x8d, 0x6c, 0x0c, 0x18, 0x48, 0x01, 0xe9, 0x49, 0x89,
   0x4c, 0x24, 0x10, 0x4c, 0x89, 0xef, 0x48, 0x89, 0xee, 0xe8, 0x76, 0xe6, 0xff, 0xff, 0x49,
   0x89, 0x6d, 0x00, 0x49, 0x89, 0x5d, 0x08, 0x4c, 0x89, 0xe8, 0x48, 0x83, 0xc4, 0x08, 0x41,
   0x5f, 0x41, 0x5e, 0x41, 0x5d, 0x41, 0x5c, 0x5d, 0x5b, 0xc3]

private def wordOperand (base : GPR) (disp : UInt8 := 0) : Operand :=
  .mem {base := some base, disp := disp.toBitVec.signExtend 64}

def decode : List UInt8 → Option Instr
  | 0x49 :: 0x89 :: 0xff :: _ => some ⟨.mov .q (.reg .r15) (.reg .rdi), 3⟩
  | 0x48 :: 0x89 :: 0xf3 :: _ => some ⟨.mov .q (.reg .rbx) (.reg .rsi), 3⟩
  | 0x48 :: 0x89 :: 0xd5 :: _ => some ⟨.mov .q (.reg .rbp) (.reg .rdx), 3⟩
  | 0x4d :: 0x8b :: 0x67 :: d :: _ => some ⟨.mov .q (.reg .r12) (wordOperand .r15 d), 4⟩
  | 0x49 :: 0x8b :: 0x4c :: 0x24 :: d :: _ => some ⟨.mov .q (.reg .rcx) (wordOperand .r12 d), 5⟩
  | 0x49 :: 0x8b :: 0x14 :: 0x24 :: _ => some ⟨.mov .q (.reg .rdx) (wordOperand .r12), 4⟩
  | 0x48 :: 0x83 :: 0xea :: n :: _ => some ⟨.bin .sub .q (.reg .rdx) (.imm (n.toBitVec.signExtend 64)), 4⟩
  | 0x48 :: 0x29 :: 0xca :: _ => some ⟨.bin .sub .q (.reg .rdx) (.reg .rcx), 3⟩
  | 0x31 :: 0xc0 :: _ => some ⟨.bin .xor .d (.reg .rax) (.reg .rax), 2⟩
  | 0x48 :: 0x39 :: 0xea :: _ => some ⟨.bin .cmp .q (.reg .rdx) (.reg .rbp), 3⟩
  | 0x72 :: d :: _ => some ⟨.jcc .b (d.toBitVec.signExtend 64), 2⟩
  | 0x4d :: 0x8d :: 0x6c :: 0x0c :: d :: _ =>
    some ⟨.lea .q .r13 {base := some .r12, index := some .rcx, disp := d.toBitVec.signExtend 64}, 5⟩
  | 0x48 :: 0x01 :: 0xe9 :: _ => some ⟨.bin .add .q (.reg .rcx) (.reg .rbp), 3⟩
  | 0x49 :: 0x89 :: 0x4c :: 0x24 :: d :: _ => some ⟨.mov .q (wordOperand .r12 d) (.reg .rcx), 5⟩
  | 0x4c :: 0x89 :: 0xef :: _ => some ⟨.mov .q (.reg .rdi) (.reg .r13), 3⟩
  | 0x48 :: 0x89 :: 0xee :: _ => some ⟨.mov .q (.reg .rsi) (.reg .rbp), 3⟩
  | 0x49 :: 0x89 :: 0x6d :: d :: _ => some ⟨.mov .q (wordOperand .r13 d) (.reg .rbp), 4⟩
  | 0x49 :: 0x89 :: 0x5d :: d :: _ => some ⟨.mov .q (wordOperand .r13 d) (.reg .rbx), 4⟩
  | 0x4c :: 0x89 :: 0xe8 :: _ => some ⟨.mov .q (.reg .rax) (.reg .r13), 3⟩
  | bytes => Discv5.Bucket.X86_64.decode bytes

def instructions : List Instr :=
  [⟨.push .q (.reg .rbx), 1⟩, ⟨.push .q (.reg .rbp), 1⟩,
   ⟨.push .q (.reg .r12), 2⟩, ⟨.push .q (.reg .r13), 2⟩,
   ⟨.push .q (.reg .r14), 2⟩, ⟨.push .q (.reg .r15), 2⟩,
   ⟨.bin .sub .q (.reg .rsp) (.imm 8), 4⟩, ⟨.mov .q (.reg .r15) (.reg .rdi), 3⟩,
   ⟨.mov .q (.reg .rbx) (.reg .rsi), 3⟩, ⟨.mov .q (.reg .rbp) (.reg .rdx), 3⟩,
   ⟨.mov .q (.reg .r12) (wordOperand .r15 16), 4⟩, ⟨.mov .q (.reg .rcx) (wordOperand .r12 16), 5⟩,
   ⟨.mov .q (.reg .rdx) (wordOperand .r12), 4⟩, ⟨.bin .sub .q (.reg .rdx) (.imm 24), 4⟩,
   ⟨.bin .sub .q (.reg .rdx) (.reg .rcx), 3⟩, ⟨.bin .xor .d (.reg .rax) (.reg .rax), 2⟩,
   ⟨.bin .cmp .q (.reg .rdx) (.reg .rbp), 3⟩, ⟨.jcc .b 35, 2⟩,
   ⟨.lea .q .r13 {base := some .r12, index := some .rcx, disp := 24}, 5⟩,
   ⟨.bin .add .q (.reg .rcx) (.reg .rbp), 3⟩, ⟨.mov .q (wordOperand .r12 16) (.reg .rcx), 5⟩,
   ⟨.mov .q (.reg .rdi) (.reg .r13), 3⟩, ⟨.mov .q (.reg .rsi) (.reg .rbp), 3⟩,
   ⟨.call (.rel (-6538#64)), 5⟩, ⟨.mov .q (wordOperand .r13) (.reg .rbp), 4⟩,
   ⟨.mov .q (wordOperand .r13 8) (.reg .rbx), 4⟩, ⟨.mov .q (.reg .rax) (.reg .r13), 3⟩,
   ⟨.bin .add .q (.reg .rsp) (.imm 8), 4⟩, ⟨.pop .q (.reg .r15), 2⟩, ⟨.pop .q (.reg .r14), 2⟩,
   ⟨.pop .q (.reg .r13), 2⟩, ⟨.pop .q (.reg .r12), 2⟩, ⟨.pop .q (.reg .rbp), 1⟩,
   ⟨.pop .q (.reg .rbx), 1⟩, ⟨.ret, 1⟩]

def offsets : List Nat :=
  [0, 1, 2, 4, 6, 8, 10, 14, 17, 20, 23, 27, 32, 36, 40, 43, 45, 48, 50, 55, 58, 63, 66, 69,
   74, 78, 82, 85, 89, 91, 93, 95, 97, 98, 99]

def memoryImage (base : Address) (mem : Mem) : List UInt8 :=
  (List.range image.length).map fun i => UInt8.ofBitVec (mem.read (base + BitVec.ofNat 64 i))

def ImageLoaded (base : Address) (mem : Mem) : Prop := memoryImage base mem = image

def fetch (base : Address) (s : Cpu) : Option Instr :=
  let offset := (s.rip - base).toNat
  if offset ∈ offsets then decode ((memoryImage base s.mem).drop offset) else none

def target (base : Address) : Address := base - 6464#64
def resume (base : Address) : Address := base + 74#64
def continuation (s : Cpu) : Address := s.mem.readSize .q s.regs.rsp
def stack (s : Cpu) : Region := ⟨s.regs.rsp - 64#64, 64⟩
def returnSlot (s : Cpu) : Region := ⟨s.regs.rsp, 8⟩

def callerCode (s : Cpu) : Region := ⟨s.rip, 100⟩
def childCode (s : Cpu) : Region := ⟨target s.rip, 11⟩
def scratchField (s : Cpu) : Address := s.regs.rdi + 16#64
def buffer (s : Cpu) : Address := s.mem.readSize .q (scratchField s)
def countField (s : Cpu) : Address := buffer s + 16#64
def capacity (s : Cpu) : Nat := (s.mem.readSize .q (buffer s)).toNat
def used (s : Cpu) : Nat := (s.mem.readSize .q (countField s)).toNat
def size (s : Cpu) : Nat := s.regs.rdx.toNat
def kind (s : Cpu) : Address := s.regs.rsi
def loan (s : Cpu) : Region := ⟨buffer s, capacity s⟩
def scratchLoan (s : Cpu) : Region := ⟨scratchField s, 8⟩
def output (s : Cpu) : Address := buffer s + BitVec.ofNat 64 (bufferHeader + used s)

abbrev Grants := Discv5.Zero.X86_64.Grants

/-- The loan covers the independently supplied writable allocation. The
private span includes the inner CALL slot. The outer return slot is read only. -/
structure Entry (grants : Grants) (actual : Nat) (s : Cpu) : Prop where
  running : s.ms = none
  forward : s.flags.df = false
  image : ImageLoaded s.rip s.mem
  childImage : Discv5.Zero.X86_64.ImageLoaded (target s.rip) s.mem
  callerValid : (callerCode s).Valid
  childValid : (childCode s).Valid
  targetBelow : 6464 ≤ s.rip.toNat
  codeApart : (callerCode s).Disjoint (childCode s)
  stackLower : 64 ≤ s.regs.rsp.toNat
  stackAligned : s.regs.rsp.toNat % 16 = 8
  returnValid : (returnSlot s).Valid
  resumedSPCanonical : canonical (s.regs.rsp + 8#64) = true
  returnCanonical : canonical (continuation s) = true
  returnExec : grants.executable (continuation s)
  returnApart : ¬ (callerCode s).Contains (continuation s) ∧ ¬ (childCode s).Contains (continuation s) ∧
    ¬ (stack s).Contains (continuation s) ∧ ¬ (loan s).Contains (continuation s)
  codeGrant : ∀ addr, (callerCode s).Contains addr ∨ (childCode s).Contains addr →
    grants.executable addr ∧ canonical addr = true
  writeStack : ∀ addr, (stack s).Contains addr → grants.readable addr ∧ grants.writable addr ∧ canonical addr = true
  readReturn : ∀ addr, (returnSlot s).Contains addr → grants.readable addr ∧ canonical addr = true
  contextValid : s.regs.rdi.toNat + 24 ≤ 2^64
  readContext : ∀ addr, (scratchLoan s).Contains addr → grants.readable addr ∧ canonical addr = true
  bufferValid : (Region.mk (buffer s) actual).Valid
  capacityHeader : capacity s = actual
  usedFits : bufferHeader + used s ≤ actual
  requestHeader : actionHeader ≤ size s
  requestAligned : size s % 8 = 0
  usedAligned : used s % 8 = 0
  actionGrant : ∀ addr, (loan s).Contains addr → grants.readable addr ∧ grants.writable addr ∧ canonical addr = true
  stackApart : ∀ addr, (stack s).Contains addr → ¬ (callerCode s).Contains addr ∧ ¬ (childCode s).Contains addr ∧
    ¬ (scratchLoan s).Contains addr ∧ ¬ (loan s).Contains addr ∧ ¬ (returnSlot s).Contains addr
  bufferApart : ∀ addr, (loan s).Contains addr → ¬ (callerCode s).Contains addr ∧ ¬ (childCode s).Contains addr ∧
    ¬ (scratchLoan s).Contains addr ∧ ¬ (returnSlot s).Contains addr

structure Access where
  pc : Address
  width : Nat
  read : Option (Address × Nat) := none
  write : Option (Address × Nat) := none

def observe (s : Cpu) (i : Instr) : Access :=
  let next := s.rip + BitVec.ofNat 64 i.len
  match i.op with
  | .mov .q (.reg _) (.mem a) => ⟨s.rip, i.len, some (a.addr s next, 8), none⟩
  | .mov .q (.mem a) _ => ⟨s.rip, i.len, none, some (a.addr s next, 8)⟩
  | .push .q _ | .call (.rel _) => ⟨s.rip, i.len, none, some (s.regs.rsp - 8#64, 8)⟩
  | .pop .q _ | .ret => ⟨s.rip, i.len, some (s.regs.rsp, 8), none⟩
  | _ => ⟨s.rip, i.len, none, none⟩

inductive Replay (base stop : Address) : Cpu → List Access → Cpu → Prop where
  | done (s : Cpu) : Replay base stop s [] s
  | next {s final : Cpu} {i : Instr} {tail : List Access} :
      s.ms = none → s.rip ≠ stop → fetch base s = some i →
      Replay base stop (step i s) tail final → Replay base stop s (observe s i :: tail) final

end Discv5.Action.X86_64
