import Models.Discv5BucketARM64
import Models.Discv5IPLANARM64
import Models.Discv5PrefixEqualARM64
import Models.Discv5IPFitsImage
import Reference.Discv5IPFits
import Proofs.Baseline

namespace Discv5.IPFits.ARM64

open Arm64 Discv5.Baseline

def instructions : List Instr :=
  [.stp .W64 (.gpr 29) .lr (.PreIndex .sp (-96)),
   .addSubImm .W64 .ADD (.gpr 29) .sp 0 false,
   .stp .W64 (.gpr 19) (.gpr 20) (.Offset .sp 16),
   .stp .W64 (.gpr 21) (.gpr 22) (.Offset .sp 32),
   .stp .W64 (.gpr 23) (.gpr 24) (.Offset .sp 48),
   .stp .W64 (.gpr 25) (.gpr 26) (.Offset .sp 64),
   .stp .W64 (.gpr 27) (.gpr 28) (.Offset .sp 80),
   .logicalShift .W64 .ORR (.gpr 28) .xzr .x0 .LSL 0,
   .logicalShift .W64 .ORR (.gpr 19) .xzr .x1 .LSL 0,
   .logicalShift .W64 .ORR (.gpr 20) .xzr .x2 .LSL 0,
   .logicalShift .W64 .ORR (.gpr 21) .xzr .x3 .LSL 0,
   .ldr .W64 .X64 false (.gpr 27) (.Offset (.gpr 28) 8),
   .ldr .W64 .X64 false (.gpr 9) (.Offset (.gpr 27) 0x808),
   .ldr .W64 .X64 false (.gpr 10) (.Offset (.gpr 27) 0x810),
   .logicalShift .W64 .ORR (.gpr 9) (.gpr 9) (.gpr 10) .LSL 0,
   .cbz .W64 false (.gpr 9) 200,
   .ldr .W64 .X64 false (.gpr 9) (.Offset (.gpr 27) 0x828),
   .cbz .W64 true (.gpr 9) 16,
   .logicalShift .W64 .ORR .x0 .xzr (.gpr 19) .LSL 0,
   .bl (-380),
   .cbz .W64 true .x0 180,
   .ldr .W64 .X64 false (.gpr 9) (.Offset (.gpr 19) 8),
   .ldr .W64 .X64 false (.gpr 26) (.Offset (.gpr 27) 0x818),
   .addSubImm .W64 .SUBS .xzr (.gpr 9) 4 false,
   .bCond .EQ 8,
   .ldr .W64 .X64 false (.gpr 26) (.Offset (.gpr 27) 0x820),
   .addSubImm .W64 .ADD (.gpr 22) (.gpr 27) 0x830 false,
   .moveWide .W64 .MOVZ (.gpr 23) 442 0,
   .moveWide .W64 .MOVZ (.gpr 24) 0 0,
   .moveWide .W64 .MOVZ (.gpr 25) 0 0,
   .ldr .W32 .B8 false (.gpr 9) (.Offset (.gpr 22) 0x68),
   .cbz .W32 false (.gpr 9) 88,
   .addSubShift .W64 .SUBS .xzr (.gpr 22) (.gpr 21) .LSL 0,
   .bCond .EQ 80,
   .ldr .W64 .X64 false (.gpr 9) (.Offset (.gpr 22) 0x50),
   .ldr .W64 .X64 false (.gpr 10) (.Offset (.gpr 19) 8),
   .addSubShift .W64 .SUBS .xzr (.gpr 9) (.gpr 10) .LSL 0,
   .bCond .NE 64,
   .addSubImm .W64 .ADD .x0 (.gpr 22) 0x58 false,
   .addSubImm .W64 .ADD .x1 (.gpr 19) 0x10 false,
   .logicalShift .W64 .ORR .x2 .xzr (.gpr 26) .LSL 0,
   .bl (-244),
   .cbz .W64 false .x0 44,
   .ldr .W64 .X64 false (.gpr 9) (.Offset (.gpr 27) 0x828),
   .cbz .W64 true (.gpr 9) 16,
   .addSubImm .W64 .ADD .x0 (.gpr 22) 0x48 false,
   .bl (-488),
   .cbz .W64 true .x0 24,
   .addSubImm .W64 .ADD (.gpr 24) (.gpr 24) 1 false,
   .ldr .W32 .B8 false (.gpr 9) (.Offset (.gpr 22) 0x69),
   .addSubShift .W64 .SUBS .xzr (.gpr 9) (.gpr 20) .LSL 0,
   .bCond .NE 8,
   .addSubImm .W64 .ADD (.gpr 25) (.gpr 25) 1 false,
   .addSubImm .W64 .ADD (.gpr 22) (.gpr 22) 0x1c0 false,
   .addSubImm .W64 .SUBS (.gpr 23) (.gpr 23) 1 false,
   .bCond .NE (-100),
   .moveWide .W64 .MOVZ .x0 0 0,
   .ldr .W64 .X64 false (.gpr 9) (.Offset (.gpr 27) 0x810),
   .cbz .W64 false (.gpr 9) 12,
   .addSubShift .W64 .SUBS .xzr (.gpr 24) (.gpr 9) .LSL 0,
   .bCond .CS 24,
   .ldr .W64 .X64 false (.gpr 9) (.Offset (.gpr 27) 0x808),
   .cbz .W64 false (.gpr 9) 12,
   .addSubShift .W64 .SUBS .xzr (.gpr 25) (.gpr 9) .LSL 0,
   .bCond .CS 8,
   .moveWide .W64 .MOVZ .x0 1 0,
   .ldp .W64 false (.gpr 27) (.gpr 28) (.Offset .sp 80),
   .ldp .W64 false (.gpr 25) (.gpr 26) (.Offset .sp 64),
   .ldp .W64 false (.gpr 23) (.gpr 24) (.Offset .sp 48),
   .ldp .W64 false (.gpr 21) (.gpr 22) (.Offset .sp 32),
   .ldp .W64 false (.gpr 19) (.gpr 20) (.Offset .sp 16),
   .ldp .W64 false (.gpr 29) .lr (.PostIndex .sp 96),
   .ret .lr]

abbrev Site := Fin 73

def sitePC (base : Address) (i : Site) : Address :=
  base + BitVec.ofNat 64 (4 * i.val)

def lanTarget (base : Address) : Address := base - 304#64

def prefixTarget (base : Address) : Address := base - 80#64

def program (base : Address) : Program := Program.ofWords base Image.arm64

def ImageLoaded (base : Address) (m : Memory) : Prop :=
  ∀ i : Site, let p := sitePC base i
    p.toNat % 4 = 0 ∧ m.canExec p 4 = true ∧ m.read32 p = Image.arm64[i.val]!

def slots : Nat := 442
def stride : Nat := 448

def callerCode (s : State) : Region := ⟨s.pc, 292⟩
def lanCode (s : State) : Region := ⟨lanTarget s.pc, 212⟩
def prefixCode (s : State) : Region := ⟨prefixTarget s.pc, 80⟩
def stack (s : State) : Region := ⟨s.sp - 96#64, 96⟩
def returnPC (s : State) : Address := s.readReg64 .lr
def context (s : State) : Address := s.readReg64 .x0 + 8
def stateBase (s : State) : Address := s.mem.read64 (context s)
def candidateBase (s : State) : Address := s.readReg64 .x1
def tableBase (s : State) : Address := stateBase s + 0x830
def slotBase (s : State) (i : Nat) : Address := tableBase s + BitVec.ofNat 64 (i * stride)

def contextLoan (s : State) : Region := ⟨context s, 8⟩
def candidateLoan (s : State) : Region := ⟨candidateBase s + 8, 24⟩
def policyLoan (s : State) : Region := ⟨stateBase s + 0x808, 40⟩
def tableLoan (s : State) : Region := ⟨tableBase s, slots * stride⟩

def endpoint (m : Memory) (p : Address) : Endpoint :=
  ⟨m.read64 (p + 8), IPLAN.ARM64.addressBytes m p⟩

def policy (s : State) : Policy :=
  let p := stateBase s
  ⟨s.mem.read64 (p + 0x810), s.mem.read64 (p + 0x808),
    s.mem.read64 (p + 0x818), s.mem.read64 (p + 0x820),
    s.mem.read64 (p + 0x828) != 0⟩

def slot (s : State) (i : Nat) : Slot :=
  let p := slotBase s i
  ⟨p, s.mem.read8 (p + 0x68) != 0, s.mem.read8 (p + 0x69), endpoint s.mem (p + 0x48)⟩

def result (s : State) : Word :=
  reference (policy s) (endpoint s.mem (candidateBase s)) (s.readReg64 .x2) (s.readReg64 .x3)
    (List.ofFn (fun i : Fin slots => slot s i.val))

/-- The linked code and the borrowed state remain stable through return. The callee owns
the stack frame exclusively, with ordinary little-endian memory and no writable code alias.
Only qualifying slots have their endpoint examined by the classifier. The family check
ensures those slots have the well-formed family of the candidate. -/
structure Entry (s : State) : Prop where
  running : s.status = .Running
  callerImage : ImageLoaded s.pc s.mem
  lanImage : IPLAN.ARM64.ImageLoaded (lanTarget s.pc) s.mem
  prefixImage : Discv5.Model.PrefixEqual.ARM64.ImageLoaded (prefixTarget s.pc) s.mem
  codeBelow : 304 ≤ s.pc.toNat
  callerValid : (callerCode s).Valid
  contextValid : (s.readReg64 .x0).toNat + 16 ≤ 2^64
  candidateValid : (candidateBase s).toNat + 32 ≤ 2^64
  tableValid : (stateBase s).toNat + 0x830 + slots * stride ≤ 2^64
  candidateFamily : (endpoint s.mem (candidateBase s)).family = 4 ∨
    (endpoint s.mem (candidateBase s)).family = 6
  prefixFits : (policy s).prefix (endpoint s.mem (candidateBase s)) ≤ 128
  contextRead : s.mem.canRead (context s) 8 = true
  candidateRead : ∀ i < (candidateLoan s).size,
    s.mem.canRead ((candidateLoan s).base + BitVec.ofNat 64 i) 1 = true
  policyRead : ∀ i < (policyLoan s).size,
    s.mem.canRead ((policyLoan s).base + BitVec.ofNat 64 i) 1 = true
  tableRead : ∀ i < (tableLoan s).size,
    s.mem.canRead ((tableLoan s).base + BitVec.ofNat 64 i) 1 = true
  stackLower : 96 ≤ s.sp.toNat
  stackAligned : s.sp.toNat % 16 = 0
  stackRead : ∀ i < 96, s.mem.canRead ((stack s).base + BitVec.ofNat 64 i) 1 = true
  stackWrite : s.mem.canWrite (stack s).base (stack s).size = true
  separateFrame : ∀ loan ∈ [callerCode s, lanCode s, prefixCode s, contextLoan s,
      candidateLoan s, policyLoan s, tableLoan s], loan.Disjoint (stack s)
  returnOutside : ∀ code ∈ [callerCode s, lanCode s, prefixCode s],
    ¬code.Contains (returnPC s)
  returnAligned : (returnPC s).toNat % 4 = 0
  returnExecutable : s.mem.canExec (returnPC s) 4 = true

abbrev Access := Discv5.Bucket.ARM64.Access

def observe (s : State) (i : Instr) : Access :=
  match i with
  | .ldr .W32 .B8 false _ mode => ⟨s.pc, some ((evalAddrMode s mode).1, 1), none⟩
  | _ => Discv5.Bucket.ARM64.observe s i

/-- Instruction classes admitted by the linked body and its two checked callees. -/
def LinkedInstruction (i : Instr) : Prop :=
  i ∈ instructions ∨ i ∈ IPLAN.ARM64.instructions ∨ i ∈ Discv5.Model.PrefixEqual.ARM64.instructions

/-- A trace of unrestricted machine retirements, stopping before the continuation. -/
inductive NativeReplay (base stop : Address) : State → List Access → State → Prop where
  | done (s : State) : NativeReplay base stop s [] s
  | next {s t : State} {i : Instr} {trace : List Access} :
      s.status = .Running → s.pc ≠ stop →
      (program base).fetchMem s.mem s.pc = some i →
      NativeReplay base stop ((program base).evalInst i s) trace t →
      NativeReplay base stop s (observe s i :: trace) t

/-- The verified execution additionally certifies instruction membership. Every
retirement still fetches from the current shared memory at the actual PC. -/
inductive Replay (base stop : Address) : State → List Access → State → Prop where
  | done (s : State) : Replay base stop s [] s
  | next {s t : State} {i : Instr} {trace : List Access} :
      s.status = .Running → s.pc ≠ stop →
      (program base).fetchMem s.mem s.pc = some i → LinkedInstruction i →
      Replay base stop ((program base).evalInst i s) trace t →
      Replay base stop s (observe s i :: trace) t

end Discv5.IPFits.ARM64
