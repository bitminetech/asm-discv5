import Models.Discv5BucketARM64
import Models.Discv5ByteEqualARM64
import Models.Discv5OwnedKeyImage
import Reference.Discv5OwnedKey

namespace Discv5.OwnedKey.ARM64

open Arm64 Discv5.Baseline

def instructions : List Instr :=
  [.stp .W64 (.gpr 29) .lr (.PreIndex .sp (-96)),
   .addSubImm .W64 .ADD (.gpr 29) .sp 0 false,
   .stp .W64 (.gpr 19) (.gpr 20) (.Offset .sp 16),
   .stp .W64 (.gpr 21) (.gpr 22) (.Offset .sp 32),
   .stp .W64 (.gpr 23) (.gpr 24) (.Offset .sp 48),
   .stp .W64 (.gpr 25) (.gpr 26) (.Offset .sp 64),
   .stp .W64 (.gpr 27) (.gpr 28) (.Offset .sp 80),
   .logicalShift .W64 .ORR (.gpr 19) .xzr .x0 .LSL 0,
   .logicalShift .W64 .ORR (.gpr 20) .xzr .x1 .LSL 0,
   .adr false (.gpr 21) 92,
   .moveWide .W64 .MOVZ (.gpr 22) 6 0,
   .ldr .W32 .B8 false (.gpr 9) (.Offset (.gpr 21) 1),
   .addSubShift .W64 .SUBS .xzr (.gpr 9) (.gpr 20) .LSL 0,
   .bCond .NE 32,
   .ldr .W32 .B8 false (.gpr 9) (.Offset (.gpr 21) 0),
   .adr false .x1 (-15820),
   .addSubShift .W64 .ADD .x1 .x1 (.gpr 9) .LSL 0,
   .logicalShift .W64 .ORR .x0 .xzr (.gpr 19) .LSL 0,
   .logicalShift .W64 .ORR .x2 .xzr (.gpr 20) .LSL 0,
   .bl (-17996),
   .cbz .W64 true .x0 20,
   .addSubImm .W64 .ADD (.gpr 21) (.gpr 21) 2 false,
   .addSubImm .W64 .SUBS (.gpr 22) (.gpr 22) 1 false,
   .bCond .NE (-48),
   .moveWide .W64 .MOVZ .x0 0 0,
   .ldp .W64 false (.gpr 27) (.gpr 28) (.Offset .sp 80),
   .ldp .W64 false (.gpr 25) (.gpr 26) (.Offset .sp 64),
   .ldp .W64 false (.gpr 23) (.gpr 24) (.Offset .sp 48),
   .ldp .W64 false (.gpr 21) (.gpr 22) (.Offset .sp 32),
   .ldp .W64 false (.gpr 19) (.gpr 20) (.Offset .sp 16),
   .ldp .W64 false (.gpr 29) .lr (.PostIndex .sp 96),
   .ret .lr]

abbrev Site := Fin 32

def metadataSlice : Int × List UInt8 := (128, Image.metadata)
def namesSlice : Int × List UInt8 := (-15760, Image.names)

def sitePC (base : Address) (i : Site) : Address :=
  base + BitVec.ofNat 64 (4 * i.val)

def target (base : Address) : Address := base - 0x4600#64

def program (base : Address) : Program := Program.ofWords base Image.arm64

def ImageLoaded (base : Address) (m : Memory) : Prop :=
  ∀ i : Site, let p := sitePC base i
    p.toNat % 4 = 0 ∧ m.canExec p 4 = true ∧ m.read32 p = Image.arm64[i.val]!

def slice (base : Address) (binding : Int × List UInt8) : Region :=
  ⟨base + BitVec.ofInt 64 binding.1, binding.2.length⟩

def sliceLoaded (m : Memory) (base : Address) (binding : Int × List UInt8) : Prop :=
  ∀ i < binding.2.length,
    m.read8 ((slice base binding).base + BitVec.ofNat 64 i) = binding.2[i]!.toBitVec

def metadata (s : State) : Region := slice s.pc metadataSlice
def names (s : State) : Region := slice s.pc namesSlice
def callerCode (s : State) : Region := ⟨s.pc, 128⟩
def calleeCode (s : State) : Region := ⟨target s.pc, 44⟩
def stack (s : State) : Region := ⟨s.sp - 96#64, 96⟩
def returnPC (s : State) : Address := s.readReg64 .lr
def key (s : State) : Address := s.readReg64 .x0
def keyLength (s : State) : Address := s.readReg64 .x1
def compared (s : State) : Bool := [2#64, 3, 4, 9].contains (keyLength s)
def input (s : State) : Region := ⟨key s, if compared s then (keyLength s).toNat else 0⟩

def keyByte (s : State) (i : Nat) : BitVec 8 := s.mem.read8 (key s + BitVec.ofNat 64 i)
def result (s : State) : Address := reference (keyByte s) (keyLength s).toNat

/-- The loader supplies the two linked constant slices and both executable images.
The caller lends the needed key bytes read-only and exclusively owns the ABI stack.
A length distinct from all supported key lengths grants an empty input. -/
structure Entry (s : State) : Prop where
  running : s.status = .Running
  callerImage : ImageLoaded s.pc s.mem
  calleeImage : Discv5.Model.ByteEqual.ARM64.ImageLoaded (target s.pc) s.mem
  metadataImage : sliceLoaded s.mem s.pc metadataSlice
  namesImage : sliceLoaded s.mem s.pc namesSlice
  callerValid : (callerCode s).Valid
  metadataValid : s.pc.toNat + 140 ≤ 2^64
  calleeBelow : 0x4600 ≤ s.pc.toNat
  stackLower : 96 ≤ s.sp.toNat
  stackAligned : s.sp.toNat % 16 = 0
  stackRead : ∀ i < 96, s.mem.canRead ((stack s).base + BitVec.ofNat 64 i) 1 = true
  stackWrite : s.mem.canWrite (stack s).base 96 = true
  inputValid : (input s).Valid
  inputRead : ∀ i < (input s).size, s.mem.canRead ((input s).base + BitVec.ofNat 64 i) 1 = true
  metadataRead : ∀ i < (metadata s).size,
    s.mem.canRead ((metadata s).base + BitVec.ofNat 64 i) 1 = true
  namesRead : ∀ i < (names s).size,
    s.mem.canRead ((names s).base + BitVec.ofNat 64 i) 1 = true
  separateStack : ∀ loan ∈ [callerCode s, calleeCode s, metadata s, names s, input s],
    loan.Disjoint (stack s)
  returnOutside : ∀ code ∈ [callerCode s, calleeCode s], ¬code.Contains (returnPC s)
  returnAligned : (returnPC s).toNat % 4 = 0
  returnExecutable : s.mem.canExec (returnPC s) 4 = true

abbrev Access := Discv5.Bucket.ARM64.Access

def observe (s : State) (i : Instr) : Access :=
  match i with
  | .ldr _ width _ _ mode => ⟨s.pc, some ((evalAddrMode s mode).1, width.bytes), none⟩
  | _ => Discv5.Bucket.ARM64.observe s i

inductive Replay (base stop : Address) : State → List Access → State → Prop where
  | done (s : State) : Replay base stop s [] s
  | next {s t : State} {i : Instr} {trace : List Access} :
      s.status = .Running → s.pc ≠ stop →
      (program base).fetchMem s.mem s.pc = some i →
      Replay base stop ((program base).evalInst i s) trace t →
      Replay base stop s (observe s i :: trace) t

end Discv5.OwnedKey.ARM64
