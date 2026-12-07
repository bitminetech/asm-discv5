import Models.Discv5ByteEqualX86_64Trace
import Requirements.Discv5ByteEqualX86_64
import Models.Discv5RequestMatchImage
import Reference.Discv5RequestMatch
import Proofs.Baseline

namespace Discv5.RequestMatch.X86_64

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
  | 0x48 :: 0x89 :: 0xd5 :: _ => some ⟨.mov .q (.reg .rbp) (.reg .rdx), 3⟩
  | 0x49 :: 0x89 :: 0xcc :: _ => some ⟨.mov .q (.reg .r12) (.reg .rcx), 3⟩
  | 0x4d :: 0x8b :: 0x6f :: 0x08 :: _ => some ⟨.mov .q (.reg .r13) (.mem (relative .r15 8)), 4⟩
  | 0x49 :: 0x81 :: 0xc5 :: 0xb0 :: 0x8e :: 0x03 :: 0x00 :: _ => some ⟨.bin .add .q (.reg .r13) (.imm 0x38eb0), 7⟩
  | 0x41 :: 0xbe :: 0x20 :: 0x00 :: 0x00 :: 0x00 :: _ => some ⟨.mov .d (.reg .r14) (.imm 32), 6⟩
  | 0x41 :: 0x80 :: 0x7d :: 0x7c :: 0x00 :: _ => some ⟨.bin .cmp .b (.mem (relative .r13 124)) (.imm 0), 5⟩
  | 0x74 :: d :: _ => some ⟨.jcc .e (d.toBitVec.signExtend 64), 2⟩
  | 0x41 :: 0x0f :: 0xb6 :: 0x45 :: 0x7d :: _ => some ⟨.movx .zero .d .b .rax (.mem (relative .r13 125)), 5⟩
  | 0x4c :: 0x39 :: 0xe0 :: _ => some ⟨.bin .cmp .q (.reg .rax) (.reg .r12), 3⟩
  | 0x75 :: d :: _ => some ⟨.jcc .ne (d.toBitVec.signExtend 64), 2⟩
  | 0x49 :: 0x3b :: 0x6d :: 0x68 :: _ => some ⟨.bin .cmp .q (.reg .rbp) (.mem (relative .r13 104)), 4⟩
  | 0x4c :: 0x89 :: 0xef :: _ => some ⟨.mov .q (.reg .rdi) (.reg .r13), 3⟩
  | 0x48 :: 0x89 :: 0xde :: _ => some ⟨.mov .q (.reg .rsi) (.reg .rbx), 3⟩
  | 0xba :: 0x20 :: 0x00 :: 0x00 :: 0x00 :: _ => some ⟨.mov .d (.reg .rdx) (.imm 32), 5⟩
  | 0xe8 :: a :: b :: c :: d :: _ => some ⟨.call (.rel (rel32 a b c d)), 5⟩
  | 0x48 :: 0x85 :: 0xc0 :: _ => some ⟨.bin .test .q (.reg .rax) (.reg .rax), 3⟩
  | 0x49 :: 0x8d :: 0x7d :: 0x48 :: _ => some ⟨.lea .q .rdi (relative .r13 72), 4⟩
  | 0x49 :: 0x8d :: 0x77 :: 0x20 :: _ => some ⟨.lea .q .rsi (relative .r15 32), 4⟩


  | 0x4c :: 0x89 :: 0xe8 :: _ => some ⟨.mov .q (.reg .rax) (.reg .r13), 3⟩
  | 0xeb :: d :: _ => some ⟨.jmp (.rel (d.toBitVec.signExtend 64)), 2⟩
  | 0x49 :: 0x81 :: 0xc5 :: 0x98 :: 0x00 :: 0x00 :: 0x00 :: _ => some ⟨.bin .add .q (.reg .r13) (.imm 152), 7⟩
  | 0x49 :: 0xff :: 0xce :: _ => some ⟨.un .dec .q (.reg .r14), 3⟩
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
   ⟨.mov .q (.reg .r15) (.reg .rdi), 3⟩,
   ⟨.mov .q (.reg .rbx) (.reg .rsi), 3⟩,
   ⟨.mov .q (.reg .rbp) (.reg .rdx), 3⟩,
   ⟨.mov .q (.reg .r12) (.reg .rcx), 3⟩,
   ⟨.mov .q (.reg .r13) (.mem (relative .r15 8)), 4⟩,
   ⟨.bin .add .q (.reg .r13) (.imm 0x38eb0), 7⟩,
   ⟨.mov .d (.reg .r14) (.imm 32), 6⟩,
   ⟨.bin .cmp .b (.mem (relative .r13 124)) (.imm 0), 5⟩,
   ⟨.jcc .e 65, 2⟩,
   ⟨.movx .zero .d .b .rax (.mem (relative .r13 125)), 5⟩,
   ⟨.bin .cmp .q (.reg .rax) (.reg .r12), 3⟩,
   ⟨.jcc .ne 55, 2⟩,
   ⟨.bin .cmp .q (.reg .rbp) (.mem (relative .r13 104)), 4⟩,
   ⟨.jcc .ne 49, 2⟩,
   ⟨.mov .q (.reg .rdi) (.reg .r13), 3⟩,
   ⟨.mov .q (.reg .rsi) (.reg .rbx), 3⟩,
   ⟨.mov .d (.reg .rdx) (.imm 32), 5⟩,
   ⟨.call (.rel (-7570)), 5⟩,
   ⟨.bin .test .q (.reg .rax) (.reg .rax), 3⟩,
   ⟨.jcc .e 28, 2⟩,
   ⟨.lea .q .rdi (relative .r13 72), 4⟩,
   ⟨.lea .q .rsi (relative .r15 32), 4⟩,
   ⟨.mov .d (.reg .rdx) (.imm 32), 5⟩,
   ⟨.call (.rel (-7593)), 5⟩,
   ⟨.bin .test .q (.reg .rax) (.reg .rax), 3⟩,
   ⟨.jcc .e 5, 2⟩,
   ⟨.mov .q (.reg .rax) (.reg .r13), 3⟩,
   ⟨.jmp (.rel 14), 2⟩,
   ⟨.bin .add .q (.reg .r13) (.imm 152), 7⟩,
   ⟨.un .dec .q (.reg .r14), 3⟩,
   ⟨.jcc .ne (-84), 2⟩,
   ⟨.bin .xor .d (.reg .rax) (.reg .rax), 2⟩,
   ⟨.bin .add .q (.reg .rsp) (.imm 8), 4⟩,
   ⟨.pop .q (.reg .r15), 2⟩,
   ⟨.pop .q (.reg .r14), 2⟩,
   ⟨.pop .q (.reg .r13), 2⟩,
   ⟨.pop .q (.reg .r12), 2⟩,
   ⟨.pop .q (.reg .rbp), 1⟩,
   ⟨.pop .q (.reg .rbx), 1⟩,
   ⟨.ret, 1⟩]

def offsets : List Nat := [0, 1, 2, 4, 6, 8, 10, 14, 17, 20, 23, 26, 30, 37, 43, 48, 50, 55, 58, 60, 64, 66, 69, 72, 77, 82, 85, 87, 91, 95, 100, 105, 108, 110, 113, 115, 122, 125, 127, 129, 133, 135, 137, 139, 141, 142, 143]

abbrev Site := Fin 47

def sitePC (base : Address) (i : Site) : Address := base + BitVec.ofNat 64 offsets[i.val]!
def instructionAt (i : Site) : Instr := instructions[i.val]!
def target (base : Address) : Address := base - 7488#64
def resume (base : Address) (ep : Bool) : Address := base + if ep then 105#64 else 82#64

def memoryImage (base : Address) (m : Mem) : List UInt8 :=
  (List.range Image.x86_64.length).map (fun i => UInt8.ofBitVec (m.read (base + BitVec.ofNat 64 i)))

def ImageLoaded (base : Address) (m : Mem) : Prop := memoryImage base m = Image.x86_64

def fetch (base : Address) (s : Cpu) : Option Instr :=
  let off := (s.rip - base).toNat
  if off < Image.x86_64.length then
    if off ∈ offsets then decode ((memoryImage base s.mem).drop off) else none
  else Discv5.Model.ByteEqual.X86_64.fetch (target base) s

def context (s : Cpu) : Address := s.regs.rdi + 8#64
def nodeId (s : Cpu) : Address := s.regs.rsi
def endpoint (s : Cpu) : Address := s.regs.rdi + 32#64
def table (s : Cpu) : Address := s.mem.readSize .q (context s) + BitVec.ofNat 64 requestsOffset
def slotAddress (base : Address) (i : Nat) : Address := base + BitVec.ofNat 64 (i * slotSize)
def slotData (s : Cpu) (i : Nat) : Slot :=
  let p := slotAddress (table s) i
  ⟨s.mem.read (p + 124#64), s.mem.read (p + 125#64), s.mem.readSize .q (p + 104#64),
    fun k => s.mem.read (p + BitVec.ofNat 64 k),
    fun k => s.mem.read (p + 72#64 + BitVec.ofNat 64 k)⟩

def query (s : Cpu) : Query :=
  ⟨s.regs.rcx, s.regs.rdx, fun k => s.mem.read (nodeId s + BitVec.ofNat 64 k),
    fun k => s.mem.read (endpoint s + BitVec.ofNat 64 k)⟩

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
  | .mov .q (.reg _) (.mem ea) | .bin .cmp .q (.reg _) (.mem ea) => ⟨s.rip, i.len, some (ea.addr s next, 8), none⟩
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
def idLoan (s : Cpu) : Region := ⟨nodeId s, 32⟩
def endpointLoan (s : Cpu) : Region := ⟨endpoint s, 32⟩
def tableLoan (s : Cpu) : Region := ⟨table s, slotCount * slotSize⟩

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
  calleeBelow : 7488 ≤ s.rip.toNat
  separateCode : (calleeCode s).Disjoint (callerCode s)
  stackLower : 64 ≤ s.regs.rsp.toNat
  stackAligned : s.regs.rsp.toNat % 16 = 8
  directionClear : s.flags.df = false
  returnSlotValid : (returnSlot s).Valid
  contextValid : s.regs.rdi.toNat + 16 ≤ 2^64
  idValid : (idLoan s).Valid
  endpointValid : s.regs.rdi.toNat + 64 ≤ 2^64
  tableValid : (s.mem.readSize .q (context s)).toNat + requestsOffset + slotCount * slotSize ≤ 2^64
  callerExecutable : Executable authority.toAuthority (callerCode s)
  calleeExecutable : Executable authority.toAuthority (calleeCode s)
  contextReadable : Readable authority.toAuthority (contextLoan s)
  idReadable : Readable authority.toAuthority (idLoan s)
  endpointReadable : Readable authority.toAuthority (endpointLoan s)
  tableReadable : Readable authority.toAuthority (tableLoan s)
  stackReadable : Readable authority.toAuthority (stack s)
  stackWritable : ∀ addr, (stack s).Contains addr → authority.write addr
  returnReadable : Readable authority.toAuthority (returnSlot s)
  stackSeparate : ∀ addr, (stack s).Contains addr →
    ¬(callerCode s).Contains addr ∧ ¬(calleeCode s).Contains addr ∧ ¬(contextLoan s).Contains addr ∧
    ¬(idLoan s).Contains addr ∧ ¬(endpointLoan s).Contains addr ∧ ¬(tableLoan s).Contains addr ∧ ¬(returnSlot s).Contains addr
  returnCanonical : canonical (continuation s) = true
  returnExecutable : authority.exec (continuation s)
  returnSeparate : ¬(callerCode s).Contains (continuation s) ∧ ¬(calleeCode s).Contains (continuation s)

end Discv5.RequestMatch.X86_64
