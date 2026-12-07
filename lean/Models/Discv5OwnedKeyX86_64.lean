import Models.Discv5ByteEqualX86_64Trace
import Requirements.Discv5ByteEqualX86_64
import Models.Discv5OwnedKeyImage
import Reference.Discv5OwnedKey

namespace Discv5.OwnedKey.X86_64

open X86 Discv5.Baseline

def ripAddress (offset : Address) : Ea := {ripRel := true, disp := offset}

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
  | 0x4c :: 0x8d :: 0x25 :: a :: b :: c :: d :: _ => some ⟨.lea .q .r12 (ripAddress (rel32 a b c d)), 7⟩
  | 0x41 :: 0xbd :: 0x06 :: 0x00 :: 0x00 :: 0x00 :: _ => some ⟨.mov .d (.reg .r13) (.imm 6), 6⟩
  | 0x41 :: 0x0f :: 0xb6 :: 0x44 :: 0x24 :: 0x01 :: _ => some ⟨.movx .zero .d .b .rax (.mem (relative .r12 1)), 6⟩
  | 0x48 :: 0x39 :: 0xe8 :: _ => some ⟨.bin .cmp .q (.reg .rax) (.reg .rbp), 3⟩
  | 0x75 :: delta :: _ => some ⟨.jcc .ne (delta.toBitVec.signExtend 64), 2⟩
  | 0x41 :: 0x0f :: 0xb6 :: 0x04 :: 0x24 :: _ => some ⟨.movx .zero .d .b .rax (.mem (relative .r12 0)), 5⟩
  | 0x48 :: 0x8d :: 0x35 :: a :: b :: c :: d :: _ => some ⟨.lea .q .rsi (ripAddress (rel32 a b c d)), 7⟩
  | 0x48 :: 0x01 :: 0xc6 :: _ => some ⟨.bin .add .q (.reg .rsi) (.reg .rax), 3⟩
  | 0x48 :: 0x89 :: 0xdf :: _ => some ⟨.mov .q (.reg .rdi) (.reg .rbx), 3⟩
  | 0x48 :: 0x89 :: 0xea :: _ => some ⟨.mov .q (.reg .rdx) (.reg .rbp), 3⟩
  | 0xe8 :: a :: b :: c :: d :: _ => some ⟨.call (.rel (rel32 a b c d)), 5⟩
  | 0x48 :: 0x85 :: 0xc0 :: _ => some ⟨.bin .test .q (.reg .rax) (.reg .rax), 3⟩
  | 0x49 :: 0x83 :: 0xc4 :: 0x02 :: _ => some ⟨.bin .add .q (.reg .r12) (.imm 2), 4⟩
  | 0x49 :: 0xff :: 0xcd :: _ => some ⟨.un .dec .q (.reg .r13), 3⟩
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
   ⟨.lea .q .r12 (ripAddress 74), 7⟩,
   ⟨.mov .d (.reg .r13) (.imm 6), 6⟩,
   ⟨.movx .zero .d .b .rax (.mem (relative .r12 1)), 6⟩,
   ⟨.bin .cmp .q (.reg .rax) (.reg .rbp), 3⟩,
   ⟨.jcc .ne 31, 2⟩,
   ⟨.movx .zero .d .b .rax (.mem (relative .r12 0)), 5⟩,
   ⟨.lea .q .rsi (ripAddress (-14712#64)), 7⟩,
   ⟨.bin .add .q (.reg .rsi) (.reg .rax), 3⟩,
   ⟨.mov .q (.reg .rdi) (.reg .rbx), 3⟩,
   ⟨.mov .q (.reg .rdx) (.reg .rbp), 3⟩,
   ⟨.call (.rel (-16838#64)), 5⟩,
   ⟨.bin .test .q (.reg .rax) (.reg .rax), 3⟩,
   ⟨.jcc .ne 11, 2⟩,
   ⟨.bin .add .q (.reg .r12) (.imm 2), 4⟩,
   ⟨.un .dec .q (.reg .r13), 3⟩,
   ⟨.jcc .ne (-51#64), 2⟩,
   ⟨.bin .xor .d (.reg .rax) (.reg .rax), 2⟩,
   ⟨.bin .add .q (.reg .rsp) (.imm 8), 4⟩,
   ⟨.pop .q (.reg .r15), 2⟩,
   ⟨.pop .q (.reg .r14), 2⟩,
   ⟨.pop .q (.reg .r13), 2⟩,
   ⟨.pop .q (.reg .r12), 2⟩,
   ⟨.pop .q (.reg .rbp), 1⟩,
   ⟨.pop .q (.reg .rbx), 1⟩,
   ⟨.ret, 1⟩]

def offsets : List Nat :=
  [0, 1, 2, 4, 6, 8, 10, 14, 17, 20, 27, 33, 39, 42, 44, 49, 56, 59, 62, 65,
   70, 73, 75, 79, 82, 84, 86, 90, 92, 94, 96, 98, 99, 100]

abbrev Site := Fin 34

def sitePC (base : Address) (i : Site) : Address := base + BitVec.ofNat 64 offsets[i.val]!
def instructionAt (i : Site) : Instr := instructions[i.val]!
def target (base : Address) : Address := base - 16768#64
def resume (base : Address) : Address := base + 70#64

def metadataSlice : Int × List UInt8 := (101, Image.metadata)
def namesSlice : Int × List UInt8 := (-14656, Image.names)

def memoryImage (base : Address) (m : Mem) : List UInt8 :=
  (List.range Image.x86_64.length).map (fun i => UInt8.ofBitVec (m.read (base + BitVec.ofNat 64 i)))

def ImageLoaded (base : Address) (m : Mem) : Prop := memoryImage base m = Image.x86_64

def fetch (base : Address) (s : Cpu) : Option Instr :=
  let off := (s.rip - base).toNat
  if off < Image.x86_64.length then
    if off ∈ offsets then decode ((memoryImage base s.mem).drop off) else none
  else Discv5.Model.ByteEqual.X86_64.fetch (target base) s

def slice (base : Address) (binding : Int × List UInt8) : Region :=
  ⟨base + BitVec.ofInt 64 binding.1, binding.2.length⟩

def sliceLoaded (m : Mem) (base : Address) (binding : Int × List UInt8) : Prop :=
  ∀ i < binding.2.length,
    m.read ((slice base binding).base + BitVec.ofNat 64 i) = binding.2[i]!.toBitVec

def metadata (s : Cpu) : Region := slice s.rip metadataSlice
def names (s : Cpu) : Region := slice s.rip namesSlice
def key (s : Cpu) : Address := s.regs.rdi
def keyLength (s : Cpu) : Address := s.regs.rsi
def compared (s : Cpu) : Bool := [2#64, 3, 4, 9].contains (keyLength s)
def input (s : Cpu) : Region := ⟨key s, if compared s then (keyLength s).toNat else 0⟩
def keyByte (s : Cpu) (i : Nat) : BitVec 8 := s.mem.read (key s + BitVec.ofNat 64 i)
def result (s : Cpu) : Address := reference (keyByte s) (keyLength s).toNat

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
  metadataImage : sliceLoaded s.mem s.rip metadataSlice
  namesImage : sliceLoaded s.mem s.rip namesSlice
  calleeBelow : 16768 ≤ s.rip.toNat
  separateCode : (calleeCode s).Disjoint (callerCode s)
  stackLower : 64 ≤ s.regs.rsp.toNat
  stackAligned : s.regs.rsp.toNat % 16 = 8
  directionClear : s.flags.df = false
  returnSlotValid : (returnSlot s).Valid
  metadataValid : s.rip.toNat + 113 ≤ 2^64
  inputValid : (input s).Valid
  callerExecutable : Executable authority.toAuthority (callerCode s)
  calleeExecutable : Executable authority.toAuthority (calleeCode s)
  inputReadable : Readable authority.toAuthority (input s)
  metadataReadable : Readable authority.toAuthority (metadata s)
  namesReadable : Readable authority.toAuthority (names s)
  stackReadable : Readable authority.toAuthority (stack s)
  stackWritable : ∀ addr, (stack s).Contains addr → authority.write addr
  returnReadable : Readable authority.toAuthority (returnSlot s)
  stackSeparate : ∀ addr, (stack s).Contains addr →
    ¬(callerCode s).Contains addr ∧ ¬(calleeCode s).Contains addr ∧ ¬(metadata s).Contains addr ∧
    ¬(names s).Contains addr ∧ ¬(input s).Contains addr ∧ ¬(returnSlot s).Contains addr
  returnCanonical : canonical (continuation s) = true
  returnExecutable : authority.exec (continuation s)
  returnSeparate : ¬(callerCode s).Contains (continuation s) ∧ ¬(calleeCode s).Contains (continuation s)

end Discv5.OwnedKey.X86_64
