import Models.Discv5EmitDoneX86_64
import Reference.Discv5EmitFound

namespace Discv5.EmitFound.X86_64
open X86 Discv5.Baseline

abbrev Site := Fin 35

def image : List UInt8 :=
  [0x53,0x55,0x41,0x54,0x41,0x55,0x41,0x56,0x41,0x57,0x48,0x83,0xec,0x08,
   0x49,0x89,0xff,0x49,0x8d,0x9f,0xc0,0x29,0x00,0x00,0x48,0x8b,0x6b,0x10,
   0x48,0x8d,0x55,0x3f,0x48,0x83,0xe2,0xf8,0xbe,0x02,0x00,0x00,0x00,0xe8,
   0x52,0xf1,0xff,0xff,0x48,0x85,0xc0,0x74,0x32,0x49,0x89,0xc4,0x49,0x89,
   0x6c,0x24,0x30,0x49,0x8d,0x7c,0x24,0x10,0x49,0x8d,0xb7,0xd8,0x08,0x00,
   0x00,0xba,0x20,0x00,0x00,0x00,0xe8,0xdf,0xd7,0xff,0xff,0x49,0x8d,0x7c,
   0x24,0x38,0x48,0x8b,0x73,0x08,0x48,0x01,0xde,0x48,0x89,0xea,0xe8,0xcb,
   0xd7,0xff,0xff,0x48,0x83,0xc4,0x08,0x41,0x5f,0x41,0x5e,0x41,0x5d,0x41,
   0x5c,0x5d,0x5b,0xc3]

private def word (base : GPR) (disp : UInt8) : Operand :=
  .mem {base := some base, disp := disp.toBitVec.signExtend 64}
private def disp32 (a b c d : UInt8) : Address :=
  (d.toBitVec ++ c.toBitVec ++ b.toBitVec ++ a.toBitVec).signExtend 64

def decode : List UInt8 → Option Instr
  | 0x49 :: 0x8d :: 0x9f :: a :: b :: c :: d :: _ =>
    some ⟨.lea .q .rbx {base := some .r15, disp := disp32 a b c d}, 7⟩
  | 0x48 :: 0x8b :: 0x6b :: d :: _ => some ⟨.mov .q (.reg .rbp) (word .rbx d), 4⟩
  | 0x48 :: 0x8d :: 0x55 :: d :: _ => some ⟨.lea .q .rdx {base := some .rbp, disp := d.toBitVec.signExtend 64}, 4⟩
  | 0x48 :: 0x83 :: 0xe2 :: d :: _ => some ⟨.bin .and .q (.reg .rdx) (.imm (d.toBitVec.signExtend 64)), 4⟩
  | 0x49 :: 0x89 :: 0xc4 :: _ => some ⟨.mov .q (.reg .r12) (.reg .rax), 3⟩
  | 0x49 :: 0x89 :: 0x6c :: 0x24 :: d :: _ => some ⟨.mov .q (word .r12 d) (.reg .rbp), 5⟩
  | 0x49 :: 0x8d :: 0x7c :: 0x24 :: d :: _ => some ⟨.lea .q .rdi {base := some .r12, disp := d.toBitVec.signExtend 64}, 5⟩
  | 0x49 :: 0x8d :: 0xb7 :: a :: b :: c :: d :: _ =>
    some ⟨.lea .q .rsi {base := some .r15, disp := disp32 a b c d}, 7⟩
  | 0x48 :: 0x8b :: 0x73 :: d :: _ => some ⟨.mov .q (.reg .rsi) (word .rbx d), 4⟩
  | 0x48 :: 0x01 :: 0xde :: _ => some ⟨.bin .add .q (.reg .rsi) (.reg .rbx), 3⟩
  | 0x48 :: 0x89 :: 0xea :: _ => some ⟨.mov .q (.reg .rdx) (.reg .rbp), 3⟩
  | bytes => Discv5.EmitDone.X86_64.decode bytes

def instructions : List Instr :=
  [⟨.push .q (.reg .rbx), 1⟩, ⟨.push .q (.reg .rbp), 1⟩,
   ⟨.push .q (.reg .r12), 2⟩, ⟨.push .q (.reg .r13), 2⟩,
   ⟨.push .q (.reg .r14), 2⟩, ⟨.push .q (.reg .r15), 2⟩,
   ⟨.bin .sub .q (.reg .rsp) (.imm 8), 4⟩, ⟨.mov .q (.reg .r15) (.reg .rdi), 3⟩,
   ⟨.lea .q .rbx {base := some .r15, disp := 0x29c0}, 7⟩,
   ⟨.mov .q (.reg .rbp) (word .rbx 16), 4⟩,
   ⟨.lea .q .rdx {base := some .rbp, disp := 63}, 4⟩,
   ⟨.bin .and .q (.reg .rdx) (.imm (-8#64)), 4⟩,
   ⟨.mov .d (.reg .rsi) (.imm 2), 5⟩, ⟨.call (.rel (-3758#64)), 5⟩,
   ⟨.bin .test .q (.reg .rax) (.reg .rax), 3⟩, ⟨.jcc .e 50, 2⟩,
   ⟨.mov .q (.reg .r12) (.reg .rax), 3⟩, ⟨.mov .q (word .r12 48) (.reg .rbp), 5⟩,
   ⟨.lea .q .rdi {base := some .r12, disp := 16}, 5⟩,
   ⟨.lea .q .rsi {base := some .r15, disp := 0x8d8}, 7⟩,
   ⟨.mov .d (.reg .rdx) (.imm 32), 5⟩, ⟨.call (.rel (-10273#64)), 5⟩,
   ⟨.lea .q .rdi {base := some .r12, disp := 56}, 5⟩,
   ⟨.mov .q (.reg .rsi) (word .rbx 8), 4⟩, ⟨.bin .add .q (.reg .rsi) (.reg .rbx), 3⟩,
   ⟨.mov .q (.reg .rdx) (.reg .rbp), 3⟩, ⟨.call (.rel (-10293#64)), 5⟩,
   ⟨.bin .add .q (.reg .rsp) (.imm 8), 4⟩, ⟨.pop .q (.reg .r15), 2⟩,
   ⟨.pop .q (.reg .r14), 2⟩, ⟨.pop .q (.reg .r13), 2⟩, ⟨.pop .q (.reg .r12), 2⟩,
   ⟨.pop .q (.reg .rbp), 1⟩, ⟨.pop .q (.reg .rbx), 1⟩, ⟨.ret, 1⟩]

def offsets : List Nat :=
 [0,1,2,4,6,8,10,14,17,24,28,32,36,41,46,49,51,54,59,64,71,76,81,86,90,93,96,101,105,107,109,111,113,114,115]

def memoryImage (base : Address) (mem : Mem) : List UInt8 :=
  (List.range image.length).map fun i => UInt8.ofBitVec (mem.read (base + BitVec.ofNat 64 i))
def ImageLoaded (base : Address) (mem : Mem) : Prop := memoryImage base mem = image
def fetch (base : Address) (s : Cpu) : Option Instr :=
  let offset := (s.rip - base).toNat
  if offset ∈ offsets then decode ((memoryImage base s.mem).drop offset) else none
def sitePC (base : Address) (i : Site) : Address := base + BitVec.ofNat 64 offsets[i]!
def actionPC (base : Address) : Address := base - 3712#64
def copyPC (base : Address) : Address := base - 10192#64
def actionResume (base : Address) : Address := sitePC base 14
def idResume (base : Address) : Address := sitePC base 22
def copyResume (base : Address) : Address := sitePC base 27
def zeroPC (base : Address) : Address := Discv5.Action.X86_64.target (actionPC base)
def callerCode (s : Cpu) : Region := ⟨s.rip, 116⟩
def actionCode (s : Cpu) : Region := ⟨actionPC s.rip, 100⟩
def zeroCode (s : Cpu) : Region := ⟨zeroPC s.rip, 11⟩
def copyCode (s : Cpu) : Region := ⟨copyPC s.rip, 9⟩
def stack (s : Cpu) : Region := ⟨s.regs.rsp - 64#64, 64⟩
def actionStack (s : Cpu) : Region := ⟨s.regs.rsp - 128#64, 64⟩
def returnSlot (s : Cpu) : Region := ⟨s.regs.rsp, 8⟩
def continuation (s : Cpu) : Address := s.mem.readSize .q s.regs.rsp
def byteList (s : Cpu) : Address := s.regs.rdi + 10688#64
def offsetField (s : Cpu) : Address := byteList s + 8#64
def lengthField (s : Cpu) : Address := byteList s + 16#64
def cachedOffset (s : Cpu) : Address := s.mem.readSize .q (offsetField s)
def cachedLength (s : Cpu) : Nat := (s.mem.readSize .q (lengthField s)).toNat
def input (s : Cpu) : Region := ⟨byteList s + cachedOffset s, cachedLength s⟩
def idLoan (s : Cpu) : Region := ⟨s.regs.rdi + 2264#64, 32⟩
def idBytes (s : Cpu) (i : Nat) : BitVec 8 := s.mem.read ((idLoan s).base + BitVec.ofNat 64 i)
def headerLoan (s : Cpu) : Region := ⟨offsetField s, 16⟩
def imageRegions (s : Cpu) : List Region := [callerCode s, actionCode s, zeroCode s, copyCode s]
def readRegions (s : Cpu) : List Region := headerLoan s :: input s :: idLoan s :: returnSlot s ::
  Discv5.Action.X86_64.scratchLoan s :: imageRegions s

structure Cache (s : Cpu) (record : EthLib.Networking.Enr.Enr) : Prop where
  encoded : ∃ bytes, record.encode = .ok bytes ∧ bytes.size = cachedLength s ∧
    ∀ i < bytes.size, s.mem.read ((input s).base + BitVec.ofNat 64 i) = bytes[i]!.toBitVec

abbrev Grants := Discv5.Action.X86_64.Grants
abbrev Access := Discv5.Action.X86_64.Access
abbrev observe := Discv5.Action.X86_64.observe

structure Entry (grants : Grants) (actual : Nat) (s : Cpu) : Prop where
  running : s.ms = none
  forward : s.flags.df = false
  image : ImageLoaded s.rip s.mem
  actionImage : Discv5.Action.X86_64.ImageLoaded (actionPC s.rip) s.mem
  zeroImage : Discv5.Zero.X86_64.ImageLoaded (zeroPC s.rip) s.mem
  copyImage : Discv5.Copy.X86_64.ImageLoaded (copyPC s.rip) s.mem
  codeValid : ∀ r ∈ imageRegions s, r.Valid
  codeBelow : 10192 ≤ s.rip.toNat
  stackLower : 128 ≤ s.regs.rsp.toNat
  stackAligned : s.regs.rsp.toNat % 16 = 8
  resumedSPCanonical : canonical (s.regs.rsp + 8#64) = true
  returnCanonical : canonical (continuation s) = true
  returnExec : grants.executable (continuation s)
  returnApart : ∀ r ∈ stack s :: actionStack s :: Discv5.Action.X86_64.loan s :: imageRegions s,
    ¬r.Contains (continuation s)
  codeGrant : ∀ r ∈ imageRegions s, ∀ a, r.Contains a → grants.executable a ∧ canonical a = true
  stackGrant : ∀ a, (stack s).Contains a ∨ (actionStack s).Contains a →
    grants.readable a ∧ grants.writable a ∧ canonical a = true
  readValid : ∀ r ∈ [headerLoan s, input s, idLoan s, returnSlot s], r.Valid
  readGrant : ∀ r ∈ [headerLoan s, input s, idLoan s, returnSlot s, Discv5.Action.X86_64.scratchLoan s], ∀ a,
    r.Contains a → grants.readable a ∧ canonical a = true
  scratchExtent : s.regs.rdi.toNat + 11016 ≤ 2^64
  cacheOffset : 24 ≤ (cachedOffset s).toNat
  cacheExtent : (cachedOffset s).toNat + cachedLength s ≤ 328
  lengthLimit : cachedLength s ≤ EthLib.Networking.Enr.MAX_RECORD_SIZE
  contextValid : s.regs.rdi.toNat + 24 ≤ 2^64
  bufferValid : (Region.mk (Discv5.Action.X86_64.buffer s) actual).Valid
  capacityHeader : Discv5.Action.X86_64.capacity s = actual
  usedFits : Action.bufferHeader + Discv5.Action.X86_64.used s ≤ actual
  usedAligned : Discv5.Action.X86_64.used s % 8 = 0
  actionGrant : ∀ a, (Discv5.Action.X86_64.loan s).Contains a →
    grants.readable a ∧ grants.writable a ∧ canonical a = true
  stacksApart : ∀ r ∈ Discv5.Action.X86_64.loan s :: readRegions s,
    r.Disjoint (stack s) ∧ r.Disjoint (actionStack s)
  bufferApart : ∀ r ∈ readRegions s, r.Disjoint (Discv5.Action.X86_64.loan s)

inductive Replay (base stop : Address) : Cpu → List Access → Cpu → Prop where
  | done (s : Cpu) : Replay base stop s [] s
  | next {s final : Cpu} {i : Instr} {tail : List Access} :
      s.ms = none → s.rip ≠ stop → fetch base s = some i →
      Replay base stop (step i s) tail final → Replay base stop s (observe s i :: tail) final

end Discv5.EmitFound.X86_64
