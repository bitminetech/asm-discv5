import Requirements.Discv5RLPBytesX86_64
import Models.Discv5ReqidOutImage
import Reference.Discv5ReqidOut

namespace Discv5.ReqidOut.X86_64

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
  | 0x49 :: 0x8d :: 0xbf :: 0x08 :: 0x2b :: 0x00 :: 0x00 :: _ =>
    some ⟨.lea .q .rdi (relative .r15 0x2b08), 7⟩
  | 0x49 :: 0x8d :: 0x77 :: 0x40 :: _ => some ⟨.lea .q .rsi (relative .r15 0x40), 4⟩
  | 0x49 :: 0x8b :: 0x57 :: 0x48 :: _ => some ⟨.mov .q (.reg .rdx) (.mem (relative .r15 0x48)), 4⟩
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
   ⟨.lea .q .rdi (relative .r15 0x2b08), 7⟩,
   ⟨.lea .q .rsi (relative .r15 0x40), 4⟩,
   ⟨.mov .q (.reg .rdx) (.mem (relative .r15 0x48)), 4⟩,
   ⟨.call (.rel (-12357)), 5⟩,
   ⟨.bin .add .q (.reg .rsp) (.imm 8), 4⟩,
   ⟨.pop .q (.reg .r15), 2⟩,
   ⟨.pop .q (.reg .r14), 2⟩,
   ⟨.pop .q (.reg .r13), 2⟩,
   ⟨.pop .q (.reg .r12), 2⟩,
   ⟨.pop .q (.reg .rbp), 1⟩,
   ⟨.pop .q (.reg .rbx), 1⟩,
   ⟨.ret, 1⟩]

def offsets : List Nat := [0, 1, 2, 4, 6, 8, 10, 14, 17, 24, 28, 32, 37, 41, 43, 45, 47, 49, 50, 51]

abbrev Site := Fin 20

def sitePC (base : Address) (i : Site) : Address := base + BitVec.ofNat 64 offsets[i.val]!
def instructionAt (i : Site) : Instr := instructions[i.val]!
def target (base : Address) : Address := base - 0x3020#64
def resume (base : Address) : Address := base + 37#64

def memoryImage (base : Address) (m : Mem) : List UInt8 :=
  (List.range Image.x86_64.length).map (fun i => UInt8.ofBitVec (m.read (base + BitVec.ofNat 64 i)))

def ImageLoaded (base : Address) (m : Mem) : Prop := memoryImage base m = Image.x86_64

def fetch (base : Address) (s : Cpu) : Option Instr :=
  let off := (s.rip - base).toNat
  if off < Image.x86_64.length then
    if off ∈ offsets then decode ((memoryImage base s.mem).drop off) else none
  else RLPBytes.X86_64.fetch (target base) s

def scratch (s : Cpu) : Address := s.regs.rdi
def source (s : Cpu) : Address := scratch s + BitVec.ofNat 64 sourceOffset
def destination (s : Cpu) : Address := scratch s + BitVec.ofNat 64 destinationOffset
def lengthAddress (s : Cpu) : Address := scratch s + BitVec.ofNat 64 lengthOffset
def length (s : Cpu) : Address := s.mem.readSize .q (lengthAddress s)
def identifier (s : Cpu) : List (BitVec 8) := RLPBytes.X86_64.readBytes s.mem (source s) (length s).toNat
def encoded (s : Cpu) : List (BitVec 8) := reference (identifier s)
def input (s : Cpu) : Region := ⟨source s, (length s).toNat⟩
def lengthLoan (s : Cpu) : Region := ⟨lengthAddress s, 8⟩
def output (s : Cpu) : Region := ⟨destination s, (encoded s).length⟩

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
  | _ => let event := RLPBytes.X86_64.observe i s
    ⟨event.ip, event.width, event.read, event.write.map (fun w => (w.1, 1))⟩

inductive Replay (base stop : Address) : Cpu → List Access → Cpu → Prop where
  | done (s : Cpu) : Replay base stop s [] s
  | next {s t : Cpu} {i : Instr} {xs : List Access}
      (live : s.ms = none) (inside : s.rip ≠ stop) (fetched : fetch base s = some i)
      (rest : Replay base stop (step i s) xs t) : Replay base stop s (observe s i :: xs) t

def callerCode (s : Cpu) : Region := ⟨s.rip, Image.x86_64.length⟩
def calleeCode (s : Cpu) : Region := ⟨target s.rip, 109⟩

abbrev Authority := RLPBytes.X86_64.Authority

/-- SysV AMD64 with clear DF. The OS supplies stable canonical execution and
memory permissions. The caller has validated the parsed length against the ID
capacity and grants exclusive write access to the framed stack and RLP output. -/
structure Entry (authority : Authority) (s : Cpu) : Prop where
  running : s.ms = none
  callerImage : ImageLoaded s.rip s.mem
  calleeImage : RLPBytes.X86_64.ImageLoaded (target s.rip) s.mem
  callerCodeValid : (callerCode s).Valid
  calleeBelow : 0x3020 ≤ s.rip.toNat
  stackLower : 64 ≤ s.regs.rsp.toNat
  stackAligned : s.regs.rsp.toNat % 16 = 8
  directionClear : s.flags.df = false
  returnSlotValid : (returnSlot s).Valid
  scratchValid : (scratch s).toNat + destinationOffset + (encoded s).length < 2^64
  lengthBound : (length s).toNat ≤ requestIdCapacity
  callerExecutable : ∀ a, (callerCode s).Contains a → authority.executable a
  calleeExecutable : ∀ a, (calleeCode s).Contains a → authority.executable a
  lengthReadable : ∀ a, (lengthLoan s).Contains a → authority.readable a
  inputReadable : ∀ a, (input s).Contains a → authority.readable a
  stackReadable : ∀ a, (stack s).Contains a → authority.readable a
  stackWritable : ∀ a, (stack s).Contains a → authority.writable a
  returnReadable : ∀ a, (returnSlot s).Contains a → authority.readable a
  outputWritable : ∀ a, (output s).Contains a → authority.writable a
  stackSeparate : ∀ loan ∈ [callerCode s, calleeCode s, lengthLoan s, input s, output s, returnSlot s],
    loan.Disjoint (stack s)
  outputSeparate : ∀ loan ∈ [callerCode s, calleeCode s, returnSlot s],
    loan.Disjoint (output s)
  returnCanonical : canonical (continuation s) = true
  callerCanonical : ∀ i < 52, canonical (s.rip + BitVec.ofNat 64 i) = true
  calleeCanonical : ∀ i < 109, canonical (target s.rip + BitVec.ofNat 64 i) = true
  returnStackCanonical : canonical (s.regs.rsp + 8#64) = true
  nestedStackCanonical : canonical (s.regs.rsp - 56#64) = true
  returnExecutable : authority.executable (continuation s)
  returnSeparate : ¬(callerCode s).Contains (continuation s) ∧ ¬(calleeCode s).Contains (continuation s)

end Discv5.ReqidOut.X86_64
