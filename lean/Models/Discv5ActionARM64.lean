import Models.Discv5ZeroARM64
import Proofs.Baseline
import Reference.Discv5Action

namespace Discv5.Action.ARM64

open Arm64 Discv5.Baseline

def words : List (BitVec 32) :=
  [0xa9ba7bfd, 0x910003fd, 0xa90153f3, 0xa9025bf5, 0xa90363f7, 0xa9046bf9, 0xa90573fb,
   0xaa0003fc, 0xaa0103f3, 0xaa0203f4, 0xf9400b95, 0xf9400aa9, 0xf94002aa, 0xd100614a,
   0xcb09014a, 0xd2800000, 0xeb14015f, 0x54000163, 0x910062b6, 0x8b0902d6, 0x8b140129,
   0xf9000aa9, 0xaa1603e0, 0xaa1403e1, 0x97fff9bc, 0xf90002d4, 0xf90006d3, 0xaa1603e0,
   0xa94573fb, 0xa9446bf9, 0xa94363f7, 0xa9425bf5, 0xa94153f3, 0xa8c67bfd, 0xd65f03c0]

private abbrev g : BitVec 5 → Reg := .gpr
private abbrev move (dst src : Reg) : Instr := .logicalShift .W64 .ORR dst .xzr src .LSL 0
private abbrev load (dst base : Reg) (offset : Int) : Instr := .ldr .W64 .X64 false dst (.Offset base offset)
private abbrev store (src base : Reg) (offset : Int) : Instr := .str .X64 src (.Offset base offset)

def instructions : List Instr :=
  [.stp .W64 (g 29) .lr (.PreIndex .sp (-96)),
   .addSubImm .W64 .ADD (g 29) .sp 0 false,
   .stp .W64 (g 19) (g 20) (.Offset .sp 16), .stp .W64 (g 21) (g 22) (.Offset .sp 32),
   .stp .W64 (g 23) (g 24) (.Offset .sp 48), .stp .W64 (g 25) (g 26) (.Offset .sp 64),
   .stp .W64 (g 27) (g 28) (.Offset .sp 80),
   move (g 28) .x0, move (g 19) .x1, move (g 20) .x2,
   load (g 21) (g 28) 16, load (g 9) (g 21) 16, load (g 10) (g 21) 0,
   .addSubImm .W64 .SUB (g 10) (g 10) 24 false,
   .addSubShift .W64 .SUB (g 10) (g 10) (g 9) .LSL 0, .moveWide .W64 .MOVZ .x0 0 0,
   .addSubShift .W64 .SUBS .xzr (g 10) (g 20) .LSL 0, .bCond .CC 44,
   .addSubImm .W64 .ADD (g 22) (g 21) 24 false,
   .addSubShift .W64 .ADD (g 22) (g 22) (g 9) .LSL 0,
   .addSubShift .W64 .ADD (g 9) (g 9) (g 20) .LSL 0,
   store (g 9) (g 21) 16, move .x0 (g 22), move .x1 (g 20), .bl (-6416),
   store (g 20) (g 22) 0, store (g 19) (g 22) 8, move .x0 (g 22),
   .ldp .W64 false (g 27) (g 28) (.Offset .sp 80), .ldp .W64 false (g 25) (g 26) (.Offset .sp 64),
   .ldp .W64 false (g 23) (g 24) (.Offset .sp 48), .ldp .W64 false (g 21) (g 22) (.Offset .sp 32),
   .ldp .W64 false (g 19) (g 20) (.Offset .sp 16), .ldp .W64 false (g 29) .lr (.PostIndex .sp 96), .ret .lr]

def program (base : Address) : Program := Program.ofWords base words [] noSyscalls
def childBase (base : Address) : Address := base - 6320#64
def resumePC (base : Address) : Address := base + 100#64
def retirePC (base : Address) : Address := base + 112#64
def sitePC (base : Address) (i : Nat) : Address := base + BitVec.ofNat 64 (4 * i)
def callerCode (s : State) : Region := ⟨s.pc, 140⟩
def calleeCode (s : State) : Region := ⟨childBase s.pc, 40⟩
def frame (s : State) : Region := ⟨s.sp - 96#64, 96⟩
def continuation (s : State) : Address := s.readReg64 .lr
def scratchField (s : State) : Address := s.readReg64 .x0 + 16#64
def buffer (s : State) : Address := s.mem.read64 (scratchField s)
def countField (s : State) : Address := buffer s + 16#64
def capacity (s : State) : Nat := (s.mem.read64 (buffer s)).toNat
def used (s : State) : Nat := (s.mem.read64 (countField s)).toNat
def size (s : State) : Nat := (s.readReg64 .x2).toNat
def kind (s : State) : BitVec 64 := s.readReg64 .x1
def loan (s : State) : Region := ⟨buffer s, capacity s⟩
def scratchLoan (s : State) : Region := ⟨scratchField s, 8⟩
def output (s : State) : Address := buffer s + BitVec.ofNat 64 (bufferHeader + used s)

def ImageLoaded (base : Address) (memory : Memory) : Prop :=
  ∀ i : Fin 35, (sitePC base i).toNat % 4 = 0 ∧ memory.canExec (sitePC base i) 4 = true ∧
    memory.read32 (sitePC base i) = words[i.val]!

def ContainsSpan (r : Region) (a : Address) (width : Nat) : Prop :=
  ∀ i < width, r.Contains (a + BitVec.ofNat 64 i)

/-- The independently supplied allocation extent must match the size field.
The used prefix is a valid action sequence, so its extent and the requested
action length are eight-byte aligned and a reservation includes its header. -/
structure Entry (actual : Nat) (s : State) : Prop where
  running : s.status = .Running
  callerImage : ImageLoaded s.pc s.mem
  calleeImage : Discv5.Zero.ARM64.ImageLoaded (childBase s.pc) s.mem
  callerValid : (callerCode s).Valid
  childValid : (calleeCode s).Valid
  childBelow : 6320 ≤ s.pc.toNat
  distinctCode : (callerCode s).Disjoint (calleeCode s)
  stackLower : 96 ≤ s.sp.toNat
  stackAligned : s.sp.toNat % 16 = 0
  stackReadable : ∀ i < 96, s.mem.canRead ((frame s).base + BitVec.ofNat 64 i) 1 = true
  stackWritable : s.mem.canWrite (frame s).base 96 = true
  inputAddressValid : (s.readReg64 .x0).toNat + 24 ≤ 2^64
  scratchReadable : s.mem.canRead (scratchField s) 8 = true
  countReadable : s.mem.canRead (countField s) 8 = true
  sizeReadable : s.mem.canRead (buffer s) 8 = true
  scratchAligned : (scratchField s).toNat % 8 = 0
  bufferAligned : (buffer s).toNat % 8 = 0
  bufferValid : (Region.mk (buffer s) actual).Valid
  sizeHeader : capacity s = actual
  usedFits : bufferHeader + used s ≤ actual
  usedAligned : used s % 8 = 0
  requestFitsHeader : actionHeader ≤ size s
  requestAligned : size s % 8 = 0
  bufferWritable : s.mem.canWrite (buffer s) actual = true
  frameApart : ∀ a, (frame s).Contains a →
    ¬ (callerCode s).Contains a ∧ ¬ (calleeCode s).Contains a ∧ ¬ (scratchLoan s).Contains a ∧ ¬ (loan s).Contains a
  bufferApart : ∀ a, (loan s).Contains a →
    ¬ (callerCode s).Contains a ∧ ¬ (calleeCode s).Contains a ∧ ¬ (scratchLoan s).Contains a
  continuationAligned : (continuation s).toNat % 4 = 0
  continuationExec : s.mem.canExec (continuation s) 4 = true
  continuationOutside : ¬ (callerCode s).Contains (continuation s) ∧ ¬ (calleeCode s).Contains (continuation s)
  continuationStable : ∀ i < 4, let a := continuation s + BitVec.ofNat 64 i
    ¬ (frame s).Contains a ∧ ¬ (loan s).Contains a

structure Access where
  pc : Address
  read : Option (Address × Nat) := none
  write : Option (Address × Nat) := none

def observe (s : State) : Instr → Access
  | .stp .W64 _ _ mode => ⟨s.pc, none, some ((evalAddrMode s mode).1, 16)⟩
  | .ldp .W64 false _ _ mode => ⟨s.pc, some ((evalAddrMode s mode).1, 16), none⟩
  | .ldr .W64 .X64 false _ mode => ⟨s.pc, some ((evalAddrMode s mode).1, 8), none⟩
  | .str .X64 _ mode => ⟨s.pc, none, some ((evalAddrMode s mode).1, 8)⟩
  | _ => ⟨s.pc, none, none⟩

inductive Replay (base stop : Address) : State → List Access → State → Prop where
  | done (s : State) : Replay base stop s [] s
  | next {s t : State} {ins : Instr} {trace : List Access} (index : Fin 35) :
      s.status = .Running → s.pc ≠ stop → s.pc = sitePC base index →
      (program base).fetchMem s.mem s.pc = some ins →
      Replay base stop ((program base).evalInst ins s) trace t → Replay base stop s (observe s ins :: trace) t

end Discv5.Action.ARM64
