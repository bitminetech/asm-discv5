import Models.Discv5EmitFoundImage
import Models.Discv5ActionARM64
import Models.Discv5CopyARM64
import Models.Discv5BucketARM64
import Reference.Discv5EmitFound

namespace Discv5.EmitFound.ARM64

open Arm64 Discv5.Baseline
open Discv5.Action.ARM64 (sitePC)
open Discv5.Bucket.ARM64 (Access)

abbrev Site := Fin 35

private abbrev g : BitVec 5 → Reg := .gpr
private abbrev move (dst src : Reg) : Instr := .logicalShift .W64 .ORR dst .xzr src .LSL 0

def instructions : List Instr :=
  [.stp .W64 (g 29) .lr (.PreIndex .sp (-96)),
   .addSubImm .W64 .ADD (g 29) .sp 0 false,
   .stp .W64 (g 19) (g 20) (.Offset .sp 16), .stp .W64 (g 21) (g 22) (.Offset .sp 32),
   .stp .W64 (g 23) (g 24) (.Offset .sp 48), .stp .W64 (g 25) (g 26) (.Offset .sp 64),
   .stp .W64 (g 27) (g 28) (.Offset .sp 80),
   move (g 28) .x0, .moveWide .W64 .MOVZ (g 19) 10688 0,
   .addSubShift .W64 .ADD (g 19) (g 28) (g 19) .LSL 0,
   .ldr .W64 .X64 false (g 20) (.Offset (g 19) 16),
   .addSubImm .W64 .ADD .x2 (g 20) 63 false,
   .logicalImm .W64 .AND .x2 .x2 0xfffffffffffffff8, .moveWide .W64 .MOVZ .x1 2 0,
   .bl (-4184), .cbz .W64 false .x0 52,
   move (g 21) .x0, .str .X64 (g 20) (.Offset (g 21) 48),
   .addSubImm .W64 .ADD .x0 (g 21) 16 false, .moveWide .W64 .MOVZ .x1 2264 0,
   .addSubShift .W64 .ADD .x1 (g 28) .x1 .LSL 0, .moveWide .W64 .MOVZ .x2 32 0,
   .bl (-10584), .addSubImm .W64 .ADD .x0 (g 21) 56 false,
   .ldr .W64 .X64 false (g 9) (.Offset (g 19) 8),
   .addSubShift .W64 .ADD .x1 (g 19) (g 9) .LSL 0, move .x2 (g 20), .bl (-10604),
   .ldp .W64 false (g 27) (g 28) (.Offset .sp 80), .ldp .W64 false (g 25) (g 26) (.Offset .sp 64),
   .ldp .W64 false (g 23) (g 24) (.Offset .sp 48), .ldp .W64 false (g 21) (g 22) (.Offset .sp 32),
   .ldp .W64 false (g 19) (g 20) (.Offset .sp 16), .ldp .W64 false (g 29) .lr (.PostIndex .sp 96), .ret .lr]

def program (base : Address) : Program := Program.ofWords base arm64Words
def actionPC (base : Address) : Address := base - 4128#64
def copyPC (base : Address) : Address := base - 10496#64
def actionResume (base : Address) : Address := sitePC base 15
def idResume (base : Address) : Address := sitePC base 23
def copyResume (base : Address) : Address := sitePC base 28

def ImageLoaded (base : Address) (memory : Memory) : Prop :=
  ∀ i : Site, (sitePC base i).toNat % 4 = 0 ∧ memory.canExec (sitePC base i) 4 = true ∧
    memory.read32 (sitePC base i) = arm64Words[i.val]!

def callerCode (s : State) : Region := ⟨s.pc, 140⟩
def actionCode (s : State) : Region := ⟨actionPC s.pc, 140⟩
def zeroCode (s : State) : Region := ⟨Discv5.Action.ARM64.childBase (actionPC s.pc), 40⟩
def copyCode (s : State) : Region := ⟨copyPC s.pc, 48⟩
def stack (s : State) : Region := ⟨s.sp - 96#64, 96⟩
def actionStack (s : State) : Region := ⟨s.sp - 192#64, 96⟩
def continuation (s : State) : Address := s.readReg64 .lr
def scratch (s : State) : Address := s.readReg64 .x0
def byteList (s : State) : Address := scratch s + 10688#64
def offsetField (s : State) : Address := byteList s + 8#64
def lengthField (s : State) : Address := byteList s + 16#64
def cachedOffset (s : State) : Address := s.mem.read64 (offsetField s)
def cachedLength (s : State) : Nat := (s.mem.read64 (lengthField s)).toNat
def input (s : State) : Region := ⟨byteList s + cachedOffset s, cachedLength s⟩
def idLoan (s : State) : Region := ⟨scratch s + 2264#64, 32⟩
def idBytes (s : State) (i : Nat) : BitVec 8 := s.mem.read8 ((idLoan s).base + BitVec.ofNat 64 i)
def headerLoan (s : State) : Region := ⟨offsetField s, 16⟩
def imageRegions (s : State) : List Region := [callerCode s, actionCode s, zeroCode s, copyCode s]
def readRegions (s : State) : List Region :=
  headerLoan s :: input s :: idLoan s :: Discv5.Action.ARM64.scratchLoan s :: imageRegions s

structure Cache (s : State) (record : EthLib.Networking.Enr.Enr) : Prop where
  encoded : ∃ bytes, record.encode = .ok bytes ∧
    bytes.size = cachedLength s ∧
    ∀ i < bytes.size, s.mem.read8 ((input s).base + BitVec.ofNat 64 i) = bytes[i]!.toBitVec

/-- Covers both the wrapper's private stack and the nested action reservation
frame. All loans refer to ordinary, stable memory through the first return. -/
structure Entry (actual : Nat) (s : State) : Prop where
  running : s.status = .Running
  callerImage : ImageLoaded s.pc s.mem
  actionImage : Discv5.Action.ARM64.ImageLoaded (actionPC s.pc) s.mem
  zeroImage : Discv5.Zero.ARM64.ImageLoaded (Discv5.Action.ARM64.childBase (actionPC s.pc)) s.mem
  copyImage : Discv5.Copy.ARM64.ImageLoaded (copyPC s.pc) s.mem
  codeValid : ∀ r ∈ imageRegions s, r.Valid
  codeBelow : 10496 ≤ s.pc.toNat
  stackLower : 192 ≤ s.sp.toNat
  stackAligned : s.sp.toNat % 16 = 0
  stackRead : ∀ i < 96, s.mem.canRead ((stack s).base + BitVec.ofNat 64 i) 1 = true
  stackWrite : s.mem.canWrite (stack s).base 96 = true
  actionStackRead : ∀ i < 96, s.mem.canRead ((actionStack s).base + BitVec.ofNat 64 i) 1 = true
  actionStackWrite : s.mem.canWrite (actionStack s).base 96 = true
  scratchExtent : (scratch s).toNat + 11016 ≤ 2^64
  offsetHeader : 24 ≤ (cachedOffset s).toNat
  recordExtent : (cachedOffset s).toNat + cachedLength s ≤ 328
  lengthLimit : cachedLength s ≤ EthLib.Networking.Enr.MAX_RECORD_SIZE
  offsetRead : s.mem.canRead (offsetField s) 8 = true
  idRead : s.mem.canRead (idLoan s).base 32 = true
  lengthRead : s.mem.canRead (lengthField s) 8 = true
  inputRead : s.mem.canRead (input s).base (cachedLength s) = true
  scratchValid : (s.readReg64 .x0).toNat + 24 ≤ 2^64
  scratchRead : s.mem.canRead (Discv5.Action.ARM64.scratchField s) 8 = true
  countRead : s.mem.canRead (Discv5.Action.ARM64.countField s) 8 = true
  capacityRead : s.mem.canRead (Discv5.Action.ARM64.buffer s) 8 = true
  scratchAligned : (Discv5.Action.ARM64.scratchField s).toNat % 8 = 0
  bufferAligned : (Discv5.Action.ARM64.buffer s).toNat % 8 = 0
  bufferValid : (Region.mk (Discv5.Action.ARM64.buffer s) actual).Valid
  sizeHeader : Discv5.Action.ARM64.capacity s = actual
  usedFits : Action.bufferHeader + Discv5.Action.ARM64.used s ≤ actual
  usedAligned : Discv5.Action.ARM64.used s % 8 = 0
  bufferWrite : s.mem.canWrite (Discv5.Action.ARM64.buffer s) actual = true
  stacksApart : ∀ r ∈ Discv5.Action.ARM64.loan s :: readRegions s,
    r.Disjoint (stack s) ∧ r.Disjoint (actionStack s)
  bufferApart : ∀ r ∈ readRegions s, r.Disjoint (Discv5.Action.ARM64.loan s)
  continuationAligned : (continuation s).toNat % 4 = 0
  continuationExec : s.mem.canExec (continuation s) 4 = true
  continuationOutside : ∀ r ∈ imageRegions s, ¬r.Contains (continuation s)
  continuationStable : ∀ i < 4, let a := continuation s + BitVec.ofNat 64 i
    ¬ (stack s).Contains a ∧ ¬ (actionStack s).Contains a ∧ ¬ (Discv5.Action.ARM64.loan s).Contains a

def observe (s : State) (i : Instr) : Access :=
  match i with
  | .ldr _ width _ _ mode => ⟨s.pc, some ((evalAddrMode s mode).1, width.bytes), none⟩
  | .str width _ mode => ⟨s.pc, none, some ((evalAddrMode s mode).1, width.bytes)⟩
  | _ => Discv5.Bucket.ARM64.observe s i

inductive Replay (base stop : Address) : State → List Access → State → Prop where
  | done (s : State) : Replay base stop s [] s
  | next {s t : State} {ins : Instr} {trace : List Access} (index : Site) :
      s.status = .Running → s.pc ≠ stop → s.pc = sitePC base index →
      (program base).fetchMem s.mem s.pc = some ins →
      Replay base stop ((program base).evalInst ins s) trace t → Replay base stop s (observe s ins :: trace) t

end Discv5.EmitFound.ARM64
