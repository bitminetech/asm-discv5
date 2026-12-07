import Arm64.Trusted.ISA.Semantics
import Models.Discv5ENRTextDecodeImage
import Models.Discv5CopyARM64
import Reference.Discv5ENRTextEthLib
import Proofs.Baseline

namespace Discv5.ENRTextDecode.ARM64

open Arm64 Discv5.Baseline

abbrev words := Image.arm64Words

def instructions : List Instr :=
  [.logicalShift .W64 .ORR (.gpr 9) .xzr .x0 .LSL 0,
   .moveWide .W64 .MOVZ .x0 5 0,
   .ldr .W64 .X64 false .x3 (.Offset (.gpr 9) 16),
   .addSubImm .W64 .SUBS .xzr .x3 4 false,
   .bCond .CC 320,
   .ldr .W64 .X64 false .x2 (.Offset (.gpr 9) 8),
   .addSubShift .W64 .ADD .x2 (.gpr 9) .x2 .LSL 0,
   .ldr .W32 .W32 false (.gpr 10) (.PostIndex .x2 4),
   .moveWide .W64 .MOVZ (.gpr 11) 28261 0,
   .moveWide .W64 .MOVK (.gpr 11) 14962 16,
   .moveWide .W64 .MOVK (.gpr 11) 0 32,
   .moveWide .W64 .MOVK (.gpr 11) 0 48,
   .addSubShift .W32 .SUBS .xzr (.gpr 10) (.gpr 11) .LSL 0,
   .bCond .NE 284,
   .addSubImm .W64 .SUB .x3 .x3 4 false,
   .logicalImm .W64 .AND (.gpr 9) .x3 3,
   .addSubImm .W64 .SUBS .xzr (.gpr 9) 1 false,
   .bCond .EQ 268,
   .moveWide .W64 .MOVZ (.gpr 10) 0 0,
   .addSubShift .W64 .SUBS .xzr (.gpr 10) .x3 .LSL 0,
   .bCond .CS 260,
   .ldr .W32 .B8 false (.gpr 11) (.RegOffset .x2 (.gpr 10) .UXTX 0),
   .addSubImm .W64 .ADD (.gpr 10) (.gpr 10) 1 false,
   .addSubImm .W32 .SUB (.gpr 12) (.gpr 11) 65 false,
   .addSubImm .W32 .SUBS .xzr (.gpr 12) 26 false,
   .bCond .CC (-24),
   .addSubImm .W32 .SUB (.gpr 12) (.gpr 11) 97 false,
   .addSubImm .W32 .SUBS .xzr (.gpr 12) 26 false,
   .bCond .CC (-36),
   .addSubImm .W32 .SUB (.gpr 12) (.gpr 11) 48 false,
   .addSubImm .W32 .SUBS .xzr (.gpr 12) 10 false,
   .bCond .CC (-48),
   .addSubImm .W32 .SUBS .xzr (.gpr 11) 45 false,
   .bCond .EQ (-56),
   .addSubImm .W32 .SUBS .xzr (.gpr 11) 95 false,
   .bCond .EQ (-64),
   .b 192,
   .moveWide .W64 .MOVZ (.gpr 9) 3 0,
   .dataProc3 .W64 (.MADD) (.gpr 9) .x3 (.gpr 9) .xzr,
   .bitfield .W64 .UBFM (.gpr 9) (.gpr 9) 2 63,
   .moveWide .W64 .MOVZ .x0 1 0,
   .ldr .W64 .X64 false (.gpr 10) (.Offset .x1 0),
   .addSubImm .W64 .SUBS (.gpr 10) (.gpr 10) 24 false,
   .bCond .CC 164,
   .addSubShift .W64 .SUBS .xzr (.gpr 10) (.gpr 9) .LSL 0,
   .bCond .CC 156,
   .moveWide .W64 .MOVZ .x0 5 0,
   .addSubImm .W64 .ADD .x4 .x1 24 false,
   .moveWide .W64 .MOVZ .x5 0 0,
   .moveWide .W64 .MOVZ .x6 0 0,
   .cbz .W64 false .x3 112,
   .ldr .W32 .B8 false (.gpr 10) (.PostIndex .x2 1),
   .addSubImm .W64 .SUB .x3 .x3 1 false,
   .addSubImm .W32 .SUB (.gpr 11) (.gpr 10) 65 false,
   .addSubImm .W32 .SUBS .xzr (.gpr 11) 26 false,
   .bCond .CC 60,
   .addSubImm .W32 .SUB (.gpr 11) (.gpr 10) 97 false,
   .addSubImm .W32 .SUBS .xzr (.gpr 11) 26 false,
   .addSubImm .W32 .ADD (.gpr 11) (.gpr 11) 26 false,
   .bCond .CC 44,
   .addSubImm .W32 .SUB (.gpr 11) (.gpr 10) 48 false,
   .addSubImm .W32 .SUBS .xzr (.gpr 11) 10 false,
   .addSubImm .W32 .ADD (.gpr 11) (.gpr 11) 52 false,
   .bCond .CC 28,
   .moveWide .W32 .MOVZ (.gpr 11) 62 0,
   .addSubImm .W32 .SUBS .xzr (.gpr 10) 45 false,
   .bCond .EQ 16,
   .moveWide .W32 .MOVZ (.gpr 11) 63 0,
   .addSubImm .W32 .SUBS .xzr (.gpr 10) 95 false,
   .bCond .NE 60,
   .logicalShift .W64 .ORR .x5 (.gpr 11) .x5 .LSL 6,
   .addSubImm .W64 .ADD .x6 .x6 6 false,
   .addSubImm .W64 .SUBS .xzr .x6 8 false,
   .bCond .CC (-92),
   .addSubImm .W64 .SUB .x6 .x6 8 false,
   .dataProc2 .W64 (.LSRV) (.gpr 10) .x5 .x6,
   .str .B8 (.gpr 10) (.PostIndex .x4 1),
   .b (-108),
   .moveWide .W64 .MOVZ (.gpr 9) 24 0,
   .str .X64 (.gpr 9) (.Offset .x1 8),
   .addSubImm .W64 .ADD (.gpr 9) .x1 24 false,
   .addSubShift .W64 .SUB (.gpr 9) .x4 (.gpr 9) .LSL 0,
   .str .X64 (.gpr 9) (.Offset .x1 16),
   .moveWide .W64 .MOVZ .x0 0 0,
   .ret .lr,
   .tbz .W32 false .x3 1 (-192),
   .addSubImm .W64 .SUB (.gpr 12) .x3 1 false,
   .ldr .W32 .B8 false (.gpr 11) (.RegOffset .x2 (.gpr 12) .UXTX 0),
   .addSubImm .W32 .SUB (.gpr 12) (.gpr 11) 65 false,
   .addSubImm .W32 .SUBS .xzr (.gpr 12) 26 false,
   .bCond .CC 28,
   .addSubImm .W32 .SUB (.gpr 12) (.gpr 11) 71 false,
   .addSubImm .W32 .SUBS .xzr (.gpr 11) 97 false,
   .bCond .CS 16,
   .addSubImm .W32 .ADD (.gpr 12) (.gpr 11) 4 false,
   .addSubImm .W32 .SUBS .xzr (.gpr 11) 57 false,
   .bCond .HI (-48),
   .tbz .W32 true .x3 0 16,
   .logicalImm .W32 .ANDS .xzr (.gpr 12) 0x0000000f0000000f,
   .bCond .NE (-60),
   .b (-252),
   .logicalImm .W32 .ANDS .xzr (.gpr 12) 0x0000000300000003,
   .bCond .NE (-72),
   .b (-264)]

def program (base : Address) : Program := Program.ofWords base words

def ImageLoaded (base : Address) (memory : Memory) : Prop :=
  ∀ i : Fin 104,
    let address := base + BitVec.ofNat 64 (4 * i.val)
    address.toNat % 4 = 0 ∧ memory.canExec address 4 = true ∧ memory.read32 address = words[i.val]!

abbrev text (s : State) := s.readReg64 .x0
abbrev record (s : State) := s.readReg64 .x1
abbrev link (s : State) := s.readReg64 .lr
abbrev textSize (s : State) := s.mem.read64 (text s)
abbrev offset (s : State) := s.mem.read64 (text s + 8#64)
abbrev count (s : State) := s.mem.read64 (text s + 16#64)
abbrev size (s : State) := s.mem.read64 (record s)
def textStart (s : State) : Address := text s + offset s
abbrev readBytes := Discv5.Copy.ARM64.readBytes
def inputBytes (s : State) : List (BitVec 8) := readBytes s.mem (textStart s) (count s).toNat
def result (s : State) : Result := ethLibReference (inputBytes s) (size s).toNat
def textRegion (s : State) : Region := ⟨text s, (textSize s).toNat⟩
def recordRegion (s : State) : Region := ⟨record s, max 24 (size s).toNat⟩
def code (s : State) : Region := ⟨s.pc, 416⟩

/-- The parser uses independent owned buffers and the full ByteList header. This
profile is ordinary user RAM with a mapped input length small enough for the
native threefold capacity calculation. Buffer bytes and permissions are stable
for the duration of the call. -/
structure Entry (s : State) : Prop where
  running : s.status = .Running
  image : ImageLoaded s.pc s.mem
  codeExtent : (code s).Valid
  inputExtent : (textRegion s).Valid
  outputExtent : (recordRegion s).Valid
  textAligned : (text s).toNat % 8 = 0
  recordAligned : (record s).toNat % 8 = 0
  layout : 24 ≤ (offset s).toNat ∧ (offset s).toNat + (count s).toNat ≤ (textSize s).toNat
  userExtent : (textSize s).toNat < 2 ^ 62
  inputSeparate : (textRegion s).Disjoint (recordRegion s)
  codeSeparate : (code s).Disjoint (recordRegion s)
  countReadable : s.mem.canRead (text s + 16#64) 8 = true
  offsetReadable : s.mem.canRead (text s + 8#64) 8 = true
  prefixReadable : (count s).toNat ≥ 4 → s.mem.canRead (textStart s) 4 = true
  charactersReadable : ∀ i < (count s).toNat, s.mem.canRead (textStart s + BitVec.ofNat 64 i) 1 = true
  sizeReadable : s.mem.canRead (record s) 8 = true
  offsetWritable : ∀ bytes, result s = .decoded bytes → s.mem.canWrite (record s + 8#64) 8 = true
  countWritable : ∀ bytes, result s = .decoded bytes → s.mem.canWrite (record s + 16#64) 8 = true
  recordWritable : ∀ bytes, result s = .decoded bytes → ∀ i < bytes.length,
    s.mem.canWrite (record s + BitVec.ofNat 64 (24 + i)) 1 = true
  stackAligned : s.sp.toNat % 16 = 0
  linkAligned : (link s).toNat % 4 = 0
  linkOutside : ¬ (code s).Contains (link s)
  linkExecutable : s.mem.canExec (link s) 4 = true

def returnedMemory (s : State) : Memory :=
  match result s with
  | .decoded bytes =>
    let m := s.mem.writeBytes (record s + 24#64) bytes
    let m := m.write64 (record s + 8#64) 24
    m.write64 (record s + 16#64) (BitVec.ofNat 64 bytes.length)
  | _ => s.mem

structure Access where
  pc : Address
  read : Option (Address × Nat)
  write : Option (Address × Nat × BitVec 64)
  deriving DecidableEq

def observe (i : Instr) (s : State) : Access :=
  ⟨s.pc, (match i with
    | .ldr _ .X64 false _ (.Offset reg off) => some (s.readReg64 reg + off, 8)
    | .ldr _ .W32 false _ (.PostIndex reg _) => some (s.readReg64 reg, 4)
    | .ldr _ .B8 false _ (.RegOffset base index .UXTX 0) =>
      some (s.readReg64 base + s.readReg64 index, 1)
    | .ldr _ .B8 false _ (.PostIndex reg _) => some (s.readReg64 reg, 1)
    | _ => none),
    (match i with
    | .str .B8 value (.PostIndex addr _) => some (s.readReg64 addr, 1, (s.readReg64 value).truncate 8 |>.zeroExtend 64)
    | .str .X64 value (.Offset addr off) => some (s.readReg64 addr + off, 8, s.readReg64 value)
    | _ => none)⟩

def applyWrite (m : Memory) (ev : Access) : Memory :=
  match ev.write with
  | some (addr, 1, value) => m.write8 addr (value.truncate 8)
  | some (addr, 8, value) => m.write64 addr value
  | _ => m

def preservedEnv (s : State) : State :=
  { s with pc := 0, mem := Memory.empty, regs := RegFile.empty, pstate := PState.zero }

def writable (r : BitVec 5) : Prop := r.toNat ≤ 6 ∨ 9 ≤ r.toNat ∧ r.toNat ≤ 12

def ProtectedRegisters (s t : State) : Prop :=
  ∀ r : BitVec 5, ¬writable r → t.regs.read r = s.regs.read r

structure Preserves (s t : State) : Prop where
  ambient : preservedEnv t = preservedEnv s
  registers : ProtectedRegisters s t

inductive Retires (base : Address) : State → List Access → State → Prop
  | done (s : State) : Retires base s [] s
  | next {s t final : State} {tail : List Access} (i : Instr)
      (live : s.status = .Running) (fetched : (program base).fetchMem s.mem s.pc = some i)
      (member : i ∈ instructions) (step : (program base).evalInst i s = t)
      (frame : Preserves s t) (memory : t.mem = applyWrite s.mem (observe i s))
      (rest : Retires base t tail final) : Retires base s (observe i s :: tail) final

def plain (base : Address) (off : Nat) : Access := ⟨base + BitVec.ofNat 64 off, none, none⟩
def read (base : Address) (off : Nat) (addr : Address) (width : Nat) : Access :=
  ⟨base + BitVec.ofNat 64 off, some (addr, width), none⟩
def write (base : Address) (off : Nat) (addr : Address) (width : Nat) (value : BitVec 64) : Access :=
  ⟨base + BitVec.ofNat 64 off, none, some (addr, width, value)⟩
def plainTrace (base : Address) (offsets : List Nat) : List Access := offsets.map (plain base)

end Discv5.ENRTextDecode.ARM64
