import Models.Discv5EmitDoneImage
import Models.Discv5ActionX86_64
import Requirements.Discv5CopyX86_64
import Reference.Discv5EmitDone

namespace Discv5.EmitDone.X86_64

open X86 Discv5.Baseline

abbrev Site := Fin 28

private def word (base : GPR) (disp : UInt8) : Operand :=
  .mem {base := some base, disp := disp.toBitVec.signExtend 64}

private def imm32 (a b c d : UInt8) : Operand :=
  .imm ((d.toBitVec ++ c.toBitVec ++ b.toBitVec ++ a.toBitVec).zeroExtend 64)

def decode : List UInt8 → Option Instr
  | 0xbe :: a :: b :: c :: d :: _ => some ⟨.mov .d (.reg .rsi) (imm32 a b c d), 5⟩
  | 0xba :: a :: b :: c :: d :: _ => some ⟨.mov .d (.reg .rdx) (imm32 a b c d), 5⟩
  | 0x48 :: 0x85 :: 0xc0 :: _ => some ⟨.bin .test .q (.reg .rax) (.reg .rax), 3⟩
  | 0x74 :: d :: _ => some ⟨.jcc .e (d.toBitVec.signExtend 64), 2⟩
  | 0x48 :: 0x89 :: 0x68 :: d :: _ => some ⟨.mov .q (word .rax d) (.reg .rbp), 4⟩
  | 0x48 :: 0x8d :: 0x78 :: d :: _ =>
    some ⟨.lea .q .rdi {base := some .rax, disp := d.toBitVec.signExtend 64}, 4⟩
  | 0x48 :: 0x89 :: 0xde :: _ => some ⟨.mov .q (.reg .rsi) (.reg .rbx), 3⟩
  | bytes => Discv5.Action.X86_64.decode bytes

def instructions : List Instr :=
  [⟨.push .q (.reg .rbx), 1⟩, ⟨.push .q (.reg .rbp), 1⟩,
   ⟨.push .q (.reg .r12), 2⟩, ⟨.push .q (.reg .r13), 2⟩,
   ⟨.push .q (.reg .r14), 2⟩, ⟨.push .q (.reg .r15), 2⟩,
   ⟨.bin .sub .q (.reg .rsp) (.imm 8), 4⟩, ⟨.mov .q (.reg .r15) (.reg .rdi), 3⟩,
   ⟨.mov .q (.reg .rbx) (.reg .rsi), 3⟩, ⟨.mov .q (.reg .rbp) (.reg .rdx), 3⟩,
   ⟨.mov .d (.reg .rsi) (.imm 3), 5⟩, ⟨.mov .d (.reg .rdx) (.imm 56), 5⟩,
   ⟨.call (.rel (-3878#64)), 5⟩, ⟨.bin .test .q (.reg .rax) (.reg .rax), 3⟩, ⟨.jcc .e 21, 2⟩,
   ⟨.mov .q (word .rax 48) (.reg .rbp), 4⟩, ⟨.lea .q .rdi {base := some .rax, disp := 16}, 4⟩,
   ⟨.mov .q (.reg .rsi) (.reg .rbx), 3⟩, ⟨.mov .d (.reg .rdx) (.imm 32), 5⟩,
   ⟨.call (.rel (-10384#64)), 5⟩,
   ⟨.bin .add .q (.reg .rsp) (.imm 8), 4⟩, ⟨.pop .q (.reg .r15), 2⟩, ⟨.pop .q (.reg .r14), 2⟩,
   ⟨.pop .q (.reg .r13), 2⟩, ⟨.pop .q (.reg .r12), 2⟩, ⟨.pop .q (.reg .rbp), 1⟩,
   ⟨.pop .q (.reg .rbx), 1⟩, ⟨.ret, 1⟩]

def offsets : List Nat :=
  [0,1,2,4,6,8,10,14,17,20,23,28,33,38,41,43,47,51,54,59,64,68,70,72,74,76,77,78]

def memoryImage (base : Address) (mem : Mem) : List UInt8 :=
  (List.range x86Image.length).map fun i => UInt8.ofBitVec (mem.read (base + BitVec.ofNat 64 i))

def ImageLoaded (base : Address) (mem : Mem) : Prop := memoryImage base mem = x86Image

def fetch (base : Address) (s : Cpu) : Option Instr :=
  let offset := (s.rip - base).toNat
  if offset ∈ offsets then decode ((memoryImage base s.mem).drop offset) else none

def sitePC (base : Address) (i : Site) : Address := base + BitVec.ofNat 64 offsets[i]!
def actionPC (base : Address) : Address := base - 3840#64
def copyPC (base : Address) : Address := base - 10320#64
def actionResume (base : Address) : Address := sitePC base 13
def copyResume (base : Address) : Address := sitePC base 20

def zeroPC (base : Address) : Address := Discv5.Action.X86_64.target (actionPC base)

def callerCode (s : Cpu) : Region := ⟨s.rip, 79⟩
def actionCode (s : Cpu) : Region := ⟨actionPC s.rip, 100⟩
def zeroCode (s : Cpu) : Region := ⟨zeroPC s.rip, 11⟩
def copyCode (s : Cpu) : Region := ⟨copyPC s.rip, 9⟩
def stack (s : Cpu) : Region := ⟨s.regs.rsp - 64#64, 64⟩
def actionStack (s : Cpu) : Region := ⟨s.regs.rsp - 128#64, 64⟩
def returnSlot (s : Cpu) : Region := ⟨s.regs.rsp, 8⟩
def continuation (s : Cpu) : Address := s.mem.readSize .q s.regs.rsp
def input (s : Cpu) : Region := ⟨s.regs.rsi, 32⟩
def targetBytes (s : Cpu) (i : Nat) : BitVec 8 := s.mem.read ((input s).base + BitVec.ofNat 64 i)
def found (s : Cpu) : Address := s.regs.rdx
def imageRegions (s : Cpu) : List Region := [callerCode s, actionCode s, zeroCode s, copyCode s]
def readRegions (s : Cpu) : List Region := input s :: returnSlot s :: Discv5.Action.X86_64.scratchLoan s :: imageRegions s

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
  codeBelow : 10320 ≤ s.rip.toNat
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
  readValid : ∀ r ∈ [input s, returnSlot s], r.Valid
  readGrant : ∀ r ∈ [input s, returnSlot s, Discv5.Action.X86_64.scratchLoan s], ∀ a,
    r.Contains a → grants.readable a ∧ canonical a = true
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

end Discv5.EmitDone.X86_64
