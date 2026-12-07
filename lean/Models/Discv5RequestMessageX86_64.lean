import Models.Discv5RequestMessageX86_64Image
import Models.Discv5StoreBEX86_64
import Models.Discv5RLPUIntX86_64
import Models.Discv5MsgFinishX86_64
import Reference.Discv5RequestMessage

namespace Discv5.RequestMessage.X86_64

open X86 Discv5.Baseline

abbrev relative := MsgFinish.X86_64.relative

def distanceEa : Ea := { base := some .rbx, index := some .r13, scale := .s2, disp := 140 }

def decode : List UInt8 → Option Instr
  | 0x49 :: 0x8d :: 0xaf :: 0x08 :: 0x2b :: 0 :: 0 :: _ => some ⟨.lea .q .rbp (relative .r15 11016), 7⟩
  | 0xc6 :: 0x45 :: 0 :: 0x88 :: _ => some ⟨.mov .b (.mem (relative .rbp 0)) (.imm 136), 4⟩
  | 0x48 :: 0x8d :: 0x7d :: 1 :: _ => some ⟨.lea .q .rdi (relative .rbp 1), 4⟩
  | 0x48 :: 0x8b :: 0x73 :: 0x68 :: _ => some ⟨.mov .q (.reg .rsi) (.mem (relative .rbx 104)), 4⟩
  | 0xba :: 8 :: 0 :: 0 :: 0 :: _ => some ⟨.mov .d (.reg .rdx) (.imm 8), 5⟩
  | 0x48 :: 0x83 :: 0xc5 :: 9 :: _ => some ⟨.bin .add .q (.reg .rbp) (.imm 9), 4⟩
  | 0x80 :: 0x7b :: 0x7d :: 1 :: _ => some ⟨.bin .cmp .b (.mem (relative .rbx 125)) (.imm 1), 4⟩
  | 0x75 :: d :: _ => some ⟨.jcc .ne (d.toBitVec.signExtend 64), 2⟩
  | 0x48 :: 0x89 :: 0xef :: _ => some ⟨.mov .q (.reg .rdi) (.reg .rbp), 3⟩
  | 0x49 :: 0x8b :: 0x47 :: 0x08 :: _ => some ⟨.mov .q (.reg .rax) (.mem (relative .r15 8)), 4⟩
  | 0x48 :: 0x8b :: 0x70 :: 0x68 :: _ => some ⟨.mov .q (.reg .rsi) (.mem (relative .rax 104)), 4⟩
  | 0x48 :: 0x89 :: 0xc2 :: _ => some ⟨.mov .q (.reg .rdx) (.reg .rax), 3⟩
  | 0xbe :: 1 :: 0 :: 0 :: 0 :: _ => some ⟨.mov .d (.reg .rsi) (.imm 1), 5⟩
  | 0xeb :: d :: _ => some ⟨.jmp (.rel (d.toBitVec.signExtend 64)), 2⟩
  | 0x49 :: 0x89 :: 0xec :: _ => some ⟨.mov .q (.reg .r12) (.reg .rbp), 3⟩
  | 0x48 :: 0xff :: 0xc5 :: _ => some ⟨.un .inc .q (.reg .rbp), 3⟩
  | 0x45 :: 0x31 :: 0xed :: _ => some ⟨.bin .xor .d (.reg .r13) (.reg .r13), 3⟩
  | 0x0f :: 0xb6 :: 0x83 :: 0x88 :: 0 :: 0 :: 0 :: _ => some ⟨.movx .zero .d .b .rax (.mem (relative .rbx 136)), 7⟩
  | 0x49 :: 0x39 :: 0xc5 :: _ => some ⟨.bin .cmp .q (.reg .r13) (.reg .rax), 3⟩
  | 0x73 :: d :: _ => some ⟨.jcc .ae (d.toBitVec.signExtend 64), 2⟩
  | 0x42 :: 0x0f :: 0xb7 :: 0xb4 :: 0x6b :: 0x8c :: 0 :: 0 :: 0 :: _ => some ⟨.movx .zero .d .w .rsi (.mem distanceEa), 9⟩
  | 0x48 :: 0x89 :: 0xc5 :: _ => some ⟨.mov .q (.reg .rbp) (.reg .rax), 3⟩
  | 0x49 :: 0xff :: 0xc5 :: _ => some ⟨.un .inc .q (.reg .r13), 3⟩
  | 0x48 :: 0x89 :: 0xe8 :: _ => some ⟨.mov .q (.reg .rax) (.reg .rbp), 3⟩
  | 0x4c :: 0x29 :: 0xe0 :: _ => some ⟨.bin .sub .q (.reg .rax) (.reg .r12), 3⟩
  | 0x05 :: 0xbf :: 0 :: 0 :: 0 :: _ => some ⟨.bin .add .d (.reg .rax) (.imm 191), 5⟩
  | 0x41 :: 0x88 :: 4 :: 0x24 :: _ => some ⟨.mov .b (.mem (relative .r12 0)) (.reg .rax), 4⟩
  | 0xbe :: 3 :: 0 :: 0 :: 0 :: _ => some ⟨.mov .d (.reg .rsi) (.imm 3), 5⟩
  | 0x4c :: 0x89 :: 0xff :: _ => some ⟨.mov .q (.reg .rdi) (.reg .r15), 3⟩
  | bytes => MsgFinish.X86_64.decode bytes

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
   ⟨.lea .q .rbp (relative .r15 11016), 7⟩,
   ⟨.mov .b (.mem (relative .rbp 0)) (.imm 136), 4⟩,
   ⟨.lea .q .rdi (relative .rbp 1), 4⟩,
   ⟨.mov .q (.reg .rsi) (.mem (relative .rbx 104)), 4⟩,
   ⟨.mov .d (.reg .rdx) (.imm 8), 5⟩,
   ⟨.call (.rel (-10273)), 5⟩,
   ⟨.bin .add .q (.reg .rbp) (.imm 9), 4⟩,
   ⟨.bin .cmp .b (.mem (relative .rbx 125)) (.imm 1), 4⟩,
   ⟨.jcc .ne 26, 2⟩,
   ⟨.mov .q (.reg .rdi) (.reg .rbp), 3⟩,
   ⟨.mov .q (.reg .rax) (.mem (relative .r15 8)), 4⟩,
   ⟨.mov .q (.reg .rsi) (.mem (relative .rax 104)), 4⟩,
   ⟨.call (.rel (-10075)), 5⟩,
   ⟨.mov .q (.reg .rdx) (.reg .rax), 3⟩,
   ⟨.mov .d (.reg .rsi) (.imm 1), 5⟩,
   ⟨.jmp (.rel 69), 2⟩,
   ⟨.mov .q (.reg .r12) (.reg .rbp), 3⟩,
   ⟨.un .inc .q (.reg .rbp), 3⟩,
   ⟨.bin .xor .d (.reg .r13) (.reg .r13), 3⟩,
   ⟨.movx .zero .d .b .rax (.mem (relative .rbx 136)), 7⟩,
   ⟨.bin .cmp .q (.reg .r13) (.reg .rax), 3⟩,
   ⟨.jcc .ae 25, 2⟩,
   ⟨.movx .zero .d .w .rsi (.mem distanceEa), 9⟩,
   ⟨.mov .q (.reg .rdi) (.reg .rbp), 3⟩,
   ⟨.call (.rel (-10123)), 5⟩,
   ⟨.mov .q (.reg .rbp) (.reg .rax), 3⟩,
   ⟨.un .inc .q (.reg .r13), 3⟩,
   ⟨.jmp (.rel (-37)), 2⟩,
   ⟨.mov .q (.reg .rax) (.reg .rbp), 3⟩,
   ⟨.bin .sub .q (.reg .rax) (.reg .r12), 3⟩,
   ⟨.bin .add .d (.reg .rax) (.imm 191), 5⟩,
   ⟨.mov .b (.mem (relative .r12 0)) (.reg .rax), 4⟩,
   ⟨.mov .q (.reg .rdx) (.reg .rbp), 3⟩,
   ⟨.mov .d (.reg .rsi) (.imm 3), 5⟩,
   ⟨.mov .q (.reg .rdi) (.reg .r15), 3⟩,
   ⟨.call (.rel (-1426)), 5⟩,
   ⟨.bin .add .q (.reg .rsp) (.imm 8), 4⟩,
   ⟨.pop .q (.reg .r15), 2⟩,
   ⟨.pop .q (.reg .r14), 2⟩,
   ⟨.pop .q (.reg .r13), 2⟩,
   ⟨.pop .q (.reg .r12), 2⟩,
   ⟨.pop .q (.reg .rbp), 1⟩,
   ⟨.pop .q (.reg .rbx), 1⟩,
   ⟨.ret, 1⟩]

def offsets : List Nat :=
  [0, 1, 2, 4, 6, 8, 10, 14, 17, 20, 27, 31, 35, 39, 44, 49, 53, 57, 59, 62, 66, 70, 75, 78, 83,
   85, 88, 91, 94, 101, 104, 106, 115, 118, 123, 126, 129, 131, 134, 137, 142, 146, 149, 154, 157,
   162, 166, 168, 170, 172, 174, 175, 176]

abbrev Site := Fin 53

def sitePC (base : Address) (i : Site) : Address := base + BitVec.ofNat 64 offsets[i.val]!
def instructionAt (i : Site) : Instr := instructions[i.val]!
def storeTarget (base : Address) : Address := base - 0x27f0#64
def uintTarget (base : Address) : Address := base - 0x2710#64
def finishTarget (base : Address) : Address := base - 0x4f0#64

def memoryImage (base : Address) (m : Mem) : List UInt8 :=
  (List.range Image.x86_64.length).map (fun i => UInt8.ofBitVec (m.read (base + BitVec.ofNat 64 i)))

def ImageLoaded (base : Address) (m : Mem) : Prop := memoryImage base m = Image.x86_64

def fetch (base : Address) (s : Cpu) : Option Instr :=
  let off := (s.rip - base).toNat
  if off < Image.x86_64.length then
    if off ∈ offsets then decode ((memoryImage base s.mem).drop off) else none
  else if (s.rip - storeTarget base).toNat < StoreBE.X86_64.imageBytes.length then
    StoreBE.X86_64.fetch (storeTarget base) s
  else if (s.rip - uintTarget base).toNat < RLPUInt.X86_64.byteImage.length then
    RLPUInt.X86_64.fetch (uintTarget base) s
  else MsgFinish.X86_64.fetch (finishTarget base) s

abbrev Access := MsgFinish.X86_64.Access

def observe (s : Cpu) (i : Instr) : Access :=
  let next := s.rip + BitVec.ofNat 64 i.len
  match i.op with
  | .bin .cmp width (.mem ea) _ | .movx _ _ width _ (.mem ea) =>
    ⟨s.rip, i.len, some (ea.addr s next, width.bytes), none⟩
  | _ => MsgFinish.X86_64.observe s i

/-- The caller and its linked routines use their checked instruction-event vocabularies. -/
def observeAt (base : Address) (s : Cpu) (i : Instr) : Access :=
  if (s.rip - base).toNat < Image.x86_64.length then observe s i else MsgFinish.X86_64.observe s i

inductive Replay (base stop : Address) : Cpu → List Access → Cpu → Prop where
  | done (s : Cpu) : Replay base stop s [] s
  | next {s t : Cpu} {i : Instr} {xs : List Access}
      (live : s.ms = none) (inside : s.rip ≠ stop) (fetched : fetch base s = some i)
      (rest : Replay base stop (step i s) xs t) : Replay base stop s (observeAt base s i :: xs) t

abbrev Authority := MsgFinish.X86_64.Authority

def scratch (s : Cpu) : Address := s.regs.rdi
def request (s : Cpu) : Address := s.regs.rsi
def requestIdValue (s : Cpu) : Address := s.mem.readSize .q (request s + 104#64)
def requestType (s : Cpu) : BitVec 8 := s.mem.read (request s + 125#64)
def context (s : Cpu) : Address := s.mem.readSize .q (scratch s + 8#64)
def sequence (s : Cpu) : Address := s.mem.readSize .q (context s + 104#64)
def distanceCount (s : Cpu) : Nat := (s.mem.read (request s + 136#64)).toNat
def distanceAddress (s : Cpu) (index : Nat) : Address :=
  request s + BitVec.ofNat 64 (140 + 2 * index)
def distanceWord (s : Cpu) (index : Nat) : BitVec 16 :=
  (s.mem.readSize .w (distanceAddress s index)).truncate 16
def distances (s : Cpu) : List (BitVec 16) :=
  (List.range (distanceCount s)).map (distanceWord s)

def callerCode (s : Cpu) : Region := ⟨s.rip, Image.x86_64.length⟩
def storeCode (s : Cpu) : Region := ⟨storeTarget s.rip, StoreBE.X86_64.imageBytes.length⟩
def uintCode (s : Cpu) : Region := ⟨uintTarget s.rip, RLPUInt.X86_64.byteImage.length⟩
def finishCode (s : Cpu) : Region := ⟨finishTarget s.rip, MsgFinish.Image.x86_64.length⟩
def headerCode (s : Cpu) : Region :=
  ⟨MsgFinish.X86_64.headerTarget (finishTarget s.rip), RLPHeader.X86_64.byteImage.length⟩
def copyCode (s : Cpu) : Region :=
  ⟨MsgFinish.X86_64.copyTarget (finishTarget s.rip), Copy.Image.x86_64.length⟩
def code (s : Cpu) : List Region :=
  [callerCode s, storeCode s, uintCode s, finishCode s, headerCode s, copyCode s]

def stack (s : Cpu) : Region := ⟨s.regs.rsp - 64#64, 64⟩
def nested (s : Cpu) : Region := ⟨s.regs.rsp - 128#64, 64⟩
def returnSlot (s : Cpu) : Region := ⟨s.regs.rsp, 8⟩
def continuation (s : Cpu) : Address := s.mem.readSize .q s.regs.rsp
def source (s : Cpu) : Address := scratch s + BitVec.ofNat 64 MsgFinish.payloadOffset
def destination (s : Cpu) : Address := scratch s + BitVec.ofNat 64 MsgFinish.messageOffset
def temporary (s : Cpu) : Region := ⟨source s, 37⟩
def output (s : Cpu) : Region := ⟨destination s, 1304⟩
def requestLoan (s : Cpu) : Region := ⟨request s, 146⟩
def stateLoan (s : Cpu) : Region := ⟨scratch s + 8#64, 8⟩
def sequenceLoan (s : Cpu) : Region := ⟨context s + 104#64, 8⟩
def readRegions (s : Cpu) : List Region :=
  [requestLoan s, stateLoan s, sequenceLoan s, returnSlot s]
def writeRegions (s : Cpu) : List Region := [stack s, nested s, temporary s, output s]

/-- Internal SysV call convention, ordinary RAM, stable mapped code and inputs,
and exclusive unaliased output, scratch, and frames throughout the call. -/
structure Entry (authority : Authority) (s : Cpu) : Prop where
  running : s.ms = none
  callerImage : ImageLoaded s.rip s.mem
  storeImage : StoreBE.X86_64.ImageLoaded (storeTarget s.rip) s.mem
  uintImage : RLPUInt.X86_64.ImageLoaded (uintTarget s.rip) s.mem
  finishImage : MsgFinish.X86_64.ImageLoaded (finishTarget s.rip) s.mem
  headerImage : RLPHeader.X86_64.ImageLoaded (MsgFinish.X86_64.headerTarget (finishTarget s.rip)) s.mem
  copyImage : Copy.X86_64.ImageLoaded (MsgFinish.X86_64.copyTarget (finishTarget s.rip)) s.mem
  callerCodeValid : (callerCode s).Valid
  calleesBelow : 10400 ≤ s.rip.toNat
  stackLower : 128 ≤ s.regs.rsp.toNat
  stackAligned : s.regs.rsp.toNat % 16 = 8
  directionClear : s.flags.df = false
  scratchValid : (scratch s).toNat + MsgFinish.payloadOffset + 37 < 2^64
  inputsValid : ∀ loan ∈ readRegions s, loan.Valid
  codeExecutable : ∀ loan ∈ code s, ∀ a, loan.Contains a → authority.executable a
  codeCanonical : ∀ loan ∈ code s, ∀ a, loan.Contains a → canonical a = true
  inputReadable : ∀ loan ∈ readRegions s, ∀ a, loan.Contains a → authority.readable a
  stackReadable : ∀ a, (stack s).Contains a ∨ (nested s).Contains a → authority.readable a
  temporaryReadable : ∀ a, (temporary s).Contains a → authority.readable a
  writable : ∀ loan ∈ writeRegions s, ∀ a, loan.Contains a → authority.writable a
  stableLoans : ∀ stable ∈ code s ++ readRegions s, ∀ exclusive ∈ writeRegions s,
    stable.Disjoint exclusive
  outputSeparate : ∀ r ∈ [stack s, nested s, temporary s], r.Disjoint (output s)
  temporarySeparate : ∀ r ∈ [stack s, nested s], r.Disjoint (temporary s)
  stackSeparate : (stack s).Disjoint (nested s)
  stackCanonical : ∀ off ≤ 128, canonical (s.regs.rsp - BitVec.ofNat 64 off) = true
  poppedStackCanonical : canonical (s.regs.rsp + 8#64) = true
  distanceFits : requestType s ≠ 1#8 → distanceCount s ≤ 3
  returnCanonical : canonical (continuation s) = true
  returnExecutable : authority.executable (continuation s)
  returnOutside : ∀ loan ∈ code s, ¬loan.Contains (continuation s)


end Discv5.RequestMessage.X86_64
