import Models.Discv5BucketARM64
import Models.Discv5CandidateFindARM64
import Models.Discv5CloserARM64
import Models.Discv5CopyARM64
import Reference.Discv5CandidateInsert

namespace Discv5.CandidateInsert.ARM64

open Arm64 Discv5.Baseline

def words : List (BitVec 32) :=
  [0xa9ba7bfd, 0x910003fd, 0xa90153f3, 0xa9025bf5, 0xa90363f7, 0xa9046bf9,
   0xa90573fb, 0xaa0003fc, 0xaa0103f3, 0xaa0203f4, 0xf9400789, 0x91012120,
   0xaa1403e1, 0xd2800402, 0x97fff48a, 0xb5000640, 0xaa1303e0, 0xaa1403e1,
   0x97ffffb6, 0xb50005c0, 0xf9401a76, 0xd2800015, 0xeb1602bf, 0x54000142,
   0xd2800e11, 0x9b114ea1, 0x9100e021, 0xaa1403e0, 0xaa1303e2, 0x97ffffcf,
   0xb5000060, 0x910006b5, 0x17fffff6, 0xf10042bf, 0x540003e2, 0xf10042df,
   0x54000043, 0xd28001f6, 0xeb1502df, 0x54000129, 0xd10006d6, 0xd2800e11,
   0x9b114ec1, 0x9100e021, 0x9101c020, 0xd2800e02, 0x97fff452, 0x17fffff7,
   0xd2800e11, 0x9b114eb7, 0x9100e2f7, 0xaa1703e0, 0xaa1403e1, 0xd2800d02,
   0x97fff44a, 0xd2800009, 0xf90036e9, 0xf9401a69, 0x91000529, 0xd280020a,
   0xeb0a013f, 0x9a8a9129, 0xf9001a69, 0xd2800020, 0x14000002, 0xd2800000,
   0xa94573fb, 0xa9446bf9, 0xa94363f7, 0xa9425bf5, 0xa94153f3, 0xa8c67bfd,
   0xd65f03c0]

def image : List UInt8 := arm64Image words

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
   .ldr .W64 .X64 false (.gpr 9) (.Offset (.gpr 28) 8),
   .addSubImm .W64 .ADD .x0 (.gpr 9) 72 false,
   .logicalShift .W64 .ORR .x1 .xzr (.gpr 20) .LSL 0,
   .moveWide .W64 .MOVZ .x2 32 0,
   .bl (-11736),
   .cbz .W64 true .x0 200,
   .logicalShift .W64 .ORR .x0 .xzr (.gpr 19) .LSL 0,
   .logicalShift .W64 .ORR .x1 .xzr (.gpr 20) .LSL 0,
   .bl (-296),
   .cbz .W64 true .x0 184,
   .ldr .W64 .X64 false (.gpr 22) (.Offset (.gpr 19) 48),
   .moveWide .W64 .MOVZ (.gpr 21) 0 0,
   .addSubShift .W64 .SUBS .xzr (.gpr 21) (.gpr 22) .LSL 0,
   .bCond .CS 40,
   .moveWide .W64 .MOVZ (.gpr 17) 112 0,
   .dataProc3 .W64 .MADD .x1 (.gpr 21) (.gpr 17) (.gpr 19),
   .addSubImm .W64 .ADD .x1 .x1 56 false,
   .logicalShift .W64 .ORR .x0 .xzr (.gpr 20) .LSL 0,
   .logicalShift .W64 .ORR .x2 .xzr (.gpr 19) .LSL 0,
   .bl (-196),
   .cbz .W64 true .x0 12,
   .addSubImm .W64 .ADD (.gpr 21) (.gpr 21) 1 false,
   .b (-40),
   .addSubImm .W64 .SUBS .xzr (.gpr 21) 16 false,
   .bCond .CS 124,
   .addSubImm .W64 .SUBS .xzr (.gpr 22) 16 false,
   .bCond .CC 8,
   .moveWide .W64 .MOVZ (.gpr 22) 15 0,
   .addSubShift .W64 .SUBS .xzr (.gpr 22) (.gpr 21) .LSL 0,
   .bCond .LS 36,
   .addSubImm .W64 .SUB (.gpr 22) (.gpr 22) 1 false,
   .moveWide .W64 .MOVZ (.gpr 17) 112 0,
   .dataProc3 .W64 .MADD .x1 (.gpr 22) (.gpr 17) (.gpr 19),
   .addSubImm .W64 .ADD .x1 .x1 56 false,
   .addSubImm .W64 .ADD .x0 .x1 112 false,
   .moveWide .W64 .MOVZ .x2 112 0,
   .bl (-11960),
   .b (-36),
   .moveWide .W64 .MOVZ (.gpr 17) 112 0,
   .dataProc3 .W64 .MADD (.gpr 23) (.gpr 21) (.gpr 17) (.gpr 19),
   .addSubImm .W64 .ADD (.gpr 23) (.gpr 23) 56 false,
   .logicalShift .W64 .ORR .x0 .xzr (.gpr 23) .LSL 0,
   .logicalShift .W64 .ORR .x1 .xzr (.gpr 20) .LSL 0,
   .moveWide .W64 .MOVZ .x2 104 0,
   .bl (-11992),
   .moveWide .W64 .MOVZ (.gpr 9) 0 0,
   .str .X64 (.gpr 9) (.Offset (.gpr 23) 104),
   .ldr .W64 .X64 false (.gpr 9) (.Offset (.gpr 19) 48),
   .addSubImm .W64 .ADD (.gpr 9) (.gpr 9) 1 false,
   .moveWide .W64 .MOVZ (.gpr 10) 16 0,
   .addSubShift .W64 .SUBS .xzr (.gpr 9) (.gpr 10) .LSL 0,
   .condSelect .W64 .CSEL (.gpr 9) (.gpr 9) (.gpr 10) .LS,
   .str .X64 (.gpr 9) (.Offset (.gpr 19) 48),
   .moveWide .W64 .MOVZ .x0 1 0,
   .b 8,
   .moveWide .W64 .MOVZ .x0 0 0,
   .ldp .W64 false (.gpr 27) (.gpr 28) (.Offset .sp 80),
   .ldp .W64 false (.gpr 25) (.gpr 26) (.Offset .sp 64),
   .ldp .W64 false (.gpr 23) (.gpr 24) (.Offset .sp 48),
   .ldp .W64 false (.gpr 21) (.gpr 22) (.Offset .sp 32),
   .ldp .W64 false (.gpr 19) (.gpr 20) (.Offset .sp 16),
   .ldp .W64 false (.gpr 29) .lr (.PostIndex .sp 96),
   .ret .lr]

abbrev Site := Fin 73

def sitePC (base : Address) (site : Site) : Address := base + BitVec.ofNat 64 (4 * site.val)

def program (base : Address) : Program := Program.ofWords base words

def ImageLoaded (base : Address) (memory : Memory) : Prop :=
  ∀ site : Site, let pc := sitePC base site
    pc.toNat % 4 = 0 ∧ memory.canExec pc 4 = true ∧ memory.read32 pc = words[site.val]!

def equalAddress (base : Address) : Address := base - 11680#64
def findAddress (base : Address) : Address := base - 224#64
def closerAddress (base : Address) : Address := base - 80#64
def copyAddress (base : Address) : Address := base - 11776#64

def callerCode (base : Address) : Region := ⟨base, 292⟩
def code (base : Address) : List Region :=
  [callerCode base, ⟨equalAddress base, 44⟩, ⟨findAddress base, 132⟩,
    ⟨closerAddress base, 68⟩, ⟨copyAddress base, 48⟩]

def frame (s : State) : Region := ⟨s.sp - 96#64, 96⟩
def stack (s : State) : Region := ⟨s.sp - 192#64, 192⟩
def returnPC (s : State) : Address := s.readReg64 .lr

def scratch (s : State) : Address := s.readReg64 .x0
def lookup (s : State) : Address := s.readReg64 .x1
def node (s : State) : Address := s.readReg64 .x2
def statePtr (s : State) : Address := s.mem.read64 (scratch s + 8#64)
def localId (s : State) : Address := statePtr s + 72#64
def countAddress (s : State) : Address := lookup s + 48#64
def count (s : State) : Nat := (s.mem.read64 (countAddress s)).toNat
def slot (s : State) (i : Nat) : Address := Reference.CandidateFind.slotAddress (lookup s) i

def scratchLoan (s : State) : Region := ⟨scratch s + 8#64, 8⟩
def localLoan (s : State) : Region := ⟨localId s, 32⟩
def nodeLoan (s : State) : Region := ⟨node s, 104⟩
def lookupLoan (s : State) : Region := ⟨lookup s, Reference.CandidateFind.lookupSize⟩
def tableLoan (s : State) : Region := ⟨countAddress s, Reference.CandidateFind.lookupSize - 48⟩

def identifier (memory : Memory) (a : Address) : Discv5.LogDistance.NodeId :=
  Reference.Closer.pack (Discv5.Model.Closer.ARM64.word memory a) 0 4

def readNode (memory : Memory) (a : Address) : Node :=
  ⟨identifier memory a, Copy.ARM64.readBytes memory (a + 32#64) 72⟩

def readSlot (s : State) (i : Nat) : Candidate :=
  ⟨readNode s.mem (slot s i), s.mem.read64 (slot s i + 104#64)⟩

def active (s : State) : List Candidate := (List.range (count s)).map (readSlot s)

def result (s : State) : Bool × List Candidate :=
  reference (identifier s.mem (localId s)) (identifier s.mem (lookup s))
    (readNode s.mem (node s)) (active s)

abbrev Access := Discv5.Bucket.ARM64.Access

def storeSite (base pc : Address) : Bool :=
  pc == sitePC base 56 || pc == sitePC base 62 ||
    pc == copyAddress base + 12#64 || pc == copyAddress base + 32#64

/-- Single-register stores occur in the table-update block and the checked
copy helper. Pair spills and other data accesses use the candidate-find trace. -/
def observe (base : Address) (s : State) : Instr → Access
  | .str .X64 _ mode =>
    if storeSite base s.pc then ⟨s.pc, none, some ((evalAddrMode s mode).1, 8)⟩ else ⟨s.pc, none, none⟩
  | .str .B8 _ mode =>
    if storeSite base s.pc then ⟨s.pc, none, some ((evalAddrMode s mode).1, 1)⟩ else ⟨s.pc, none, none⟩
  | other => Discv5.CandidateFind.ARM64.observe s other

inductive Replay (base stop : Address) : State → List Access → State → Prop where
  | done (s : State) : Replay base stop s [] s
  | next {s t : State} {i : Instr} {events : List Access}
      (running : s.status = .Running) (inside : s.pc ≠ stop)
      (fetched : (program base).fetchMem s.mem s.pc = some i)
      (tail : Replay base stop ((program base).evalInst i s) events t) :
      Replay base stop s (observe base s i :: events) t

/-- The candidate table and both stack frames are exclusively owned. The
query node, local ID, scratch pointer and code are stable ordinary RAM. -/
structure Entry (s : State) : Prop where
  live : s.status = .Running
  callerImage : ImageLoaded s.pc s.mem
  equalImage : Discv5.Model.ByteEqual.ARM64.ImageLoaded (equalAddress s.pc) s.mem
  findImage : Discv5.CandidateFind.ARM64.ImageLoaded (findAddress s.pc) s.mem
  closerImage : Discv5.Model.Closer.ARM64.ImageLoaded (closerAddress s.pc) s.mem
  copyImage : Discv5.Copy.ARM64.ImageLoaded (copyAddress s.pc) s.mem
  codeBelow : 11776 ≤ s.pc.toNat
  codeValid : ∀ r ∈ code s.pc, r.Valid
  stackLower : 192 ≤ s.sp.toNat
  stackAligned : s.sp.toNat % 16 = 0
  stackRead : ∀ i < 192, s.mem.canRead ((stack s).base + BitVec.ofNat 64 i) 1 = true
  stackWrite : s.mem.canWrite (stack s).base 192 = true
  scratchValid : (scratch s).toNat + 16 ≤ 2^64
  localValid : (statePtr s).toNat + 104 ≤ 2^64
  nodeValid : (nodeLoan s).Valid
  lookupValid : (lookupLoan s).Valid
  scratchRead : s.mem.canRead (scratchLoan s).base 8 = true
  localRead : s.mem.canRead (localId s) 32 = true
  nodeRead : s.mem.canRead (node s) 104 = true
  lookupRead : s.mem.canRead (lookup s) (lookupLoan s).size = true
  tableWrite : s.mem.canWrite (tableLoan s).base (tableLoan s).size = true
  countLimit : count s ≤ capacity
  writableSeparate : ∀ r ∈ code s.pc ++ [scratchLoan s, localLoan s, nodeLoan s],
    r.Disjoint (stack s) ∧ r.Disjoint (tableLoan s)
  stackLookup : (lookupLoan s).Disjoint (stack s)
  returnAligned : (returnPC s).toNat % 4 = 0
  returnExecutable : s.mem.canExec (returnPC s) 4 = true
  returnOutside : ∀ i < 4, let p := returnPC s + BitVec.ofNat 64 i
    (∀ r ∈ code s.pc, ¬r.Contains p) ∧ ¬(stack s).Contains p ∧ ¬(tableLoan s).Contains p

end Discv5.CandidateInsert.ARM64
