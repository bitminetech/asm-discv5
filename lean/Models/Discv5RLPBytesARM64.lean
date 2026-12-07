import Arm64.Trusted.ISA.Semantics
import Models.Discv5RLPBytesImage
import Reference.Discv5RLPBytes
import Proofs.Baseline
import Models.Discv5CopyARM64

namespace Discv5.RLPBytes.ARM64

open Arm64 Discv5.Baseline

abbrev words := Image.arm64Words

def instructions : List Instr :=
  [.addSubImm .W64 .SUBS .xzr .x2 1 false,
   .bCond .NE 24,
   .ldr .W32 .B8 false .x3 (.Offset .x1 0),
   .addSubImm .W32 .SUBS .xzr .x3 128 false,
   .bCond .CS 12,
   .str .B8 .x3 (.PostIndex .x0 1),
   .ret .lr,
   .logicalShift .W64 .ORR (.gpr 7) .xzr .x1 .LSL 0,
   .logicalShift .W64 .ORR .x1 .xzr .x2 .LSL 0,
   .addSubImm .W64 .SUBS .xzr .x1 55 false,
   .bCond .HI 16,
   .addSubImm .W64 .ADD .x3 .x1 128 false,
   .str .B8 .x3 (.PostIndex .x0 1),
   .b 52,
   .dataProc1 .W64 .CLZ .x3 .x1,
   .moveWide .W64 .MOVZ .x4 64 0,
   .addSubShift .W64 .SUB .x4 .x4 .x3 .LSL 0,
   .addSubImm .W64 .ADD .x4 .x4 7 false,
   .bitfield .W64 .UBFM .x4 .x4 3 63,
   .addSubImm .W64 .ADD .x3 .x4 183 false,
   .str .B8 .x3 (.PostIndex .x0 1),
   .bitfield .W64 .UBFM .x5 .x4 61 60,
   .addSubImm .W64 .SUB .x5 .x5 8 false,
   .dataProc2 .W64 .LSRV .x6 .x1 .x5,
   .str .B8 .x6 (.PostIndex .x0 1),
   .cbz .W64 true .x5 (-12),
   .cbz .W64 false .x2 20,
   .ldr .W32 .B8 false .x3 (.PostIndex (.gpr 7) 1),
   .str .B8 .x3 (.PostIndex .x0 1),
   .addSubImm .W64 .SUB .x2 .x2 1 false,
   .b (-16),
   .ret .lr]

def program (base : Address) : Program := Program.ofWords base words

def ImageLoaded (base : Address) (memory : Memory) : Prop :=
  ∀ i : Fin 32,
    let address := base + BitVec.ofNat 64 (4 * i.val)
    address.toNat % 4 = 0 ∧ memory.canExec address 4 = true ∧ memory.read32 address = words[i.val]!

abbrev length (s : State) : BitVec 64 := s.readReg64 .x2
abbrev src (s : State) : Address := s.readReg64 .x1
abbrev dst (s : State) : Address := s.readReg64 .x0
abbrev readBytes := Discv5.Copy.ARM64.readBytes
def dataBytes (s : State) : List (BitVec 8) := readBytes s.mem (src s) (length s).toNat
def result (s : State) : List (BitVec 8) := reference (dataBytes s)
def input (s : State) : Region := ⟨src s, (length s).toNat⟩
def output (s : State) : Region := ⟨dst s, (result s).length⟩
def code (s : State) : Region := ⟨s.pc, 128⟩
def continuation (s : State) : Address := s.readReg64 .lr

/-- An exclusive output loan is disjoint from the source and executable image.
The native loops copy forward after emitting the header. The ENR builder uses
distinct record, payload, signature and entry storage, and the packet
helpers read from parsed context and write to their separate output buffer. -/
structure Entry (s : State) : Prop where
  running : s.status = .Running
  loaded : ImageLoaded s.pc s.mem
  inputExtent : (input s).Valid
  outputExtent : (output s).Valid
  pointerNoWrap : (output s).base.toNat + (output s).size < 2 ^ 64
  codeExtent : (code s).Valid
  codeDisjoint : (code s).Disjoint (output s)
  sourceDisjoint : (input s).Disjoint (output s)
  readable : ∀ i < (input s).size, s.mem.canRead ((input s).base + BitVec.ofNat 64 i) 1 = true
  writable : ∀ i < (output s).size,
    s.mem.canWrite ((output s).base + BitVec.ofNat 64 i) 1 = true
  stackAligned : s.sp.toNat % 16 = 0
  linkAligned : (continuation s).toNat % 4 = 0
  linkOutside : ¬ (code s).Contains (continuation s)
  linkExecutable : s.mem.canExec (continuation s) 4 = true

structure Access where
  pc : Address
  read : Option Address
  write : Option (Address × BitVec 8)
  deriving DecidableEq

def observe (instruction : Instr) (s : State) : Access :=
  ⟨s.pc, (match instruction with
    | .ldr .W32 .B8 false _ (.Offset .x1 0) => some (src s)
    | .ldr .W32 .B8 false _ (.PostIndex (.gpr 7) 1) => some (s.readReg64 (.gpr 7))
    | _ => none), match instruction with
    | .str .B8 reg (.PostIndex .x0 _) => some (s.readReg64 .x0, (s.readReg64 reg).truncate 8)
    | _ => none⟩

def preservedEnv (s : State) : State :=
  { s with pc := 0, mem := Memory.empty, regs := RegFile.empty, pstate := PState.zero }

def ProtectedRegisters (s t : State) : Prop :=
  ∀ i : BitVec 5, 8 ≤ i.toNat → t.regs.read i = s.regs.read i

structure Preserves (s t : State) : Prop where
  ambient : preservedEnv t = preservedEnv s
  registers : ProtectedRegisters s t

def applyWrite (m : Memory) (event : Access) : Memory :=
  match event.write with
  | none => m
  | some (a, byte) => m.write8 a byte

inductive Retires (base : Address) : State → List Access → State → Prop
  | done (s : State) : Retires base s [] s
  | next {s t final : State} {tail : List Access} (i : Instr)
      (live : s.status = .Running) (fetched : (program base).fetchMem s.mem s.pc = some i)
      (member : i ∈ instructions) (step : (program base).evalInst i s = t)
      (frame : Preserves s t) (memory : t.mem = applyWrite s.mem (observe i s))
      (rest : Retires base t tail final) : Retires base s (observe i s :: tail) final

def plain (base : Address) (off : Nat) : Access := ⟨base + BitVec.ofNat 64 off, none, none⟩
def read (base : Address) (off : Nat) (p : Address) : Access := ⟨base + BitVec.ofNat 64 off, some p, none⟩
def write (base : Address) (off : Nat) (p : Address) (byte : BitVec 8) : Access :=
  ⟨base + BitVec.ofNat 64 off, none, some (p, byte)⟩
def noWrite (base : Address) (offsets : List Nat) : List Access := offsets.map (plain base)

def loopTrace (base pointer : Address) (value : BitVec 64) : Nat → List Access
  | 0 => []
  | n + 1 => noWrite base [88, 92] ++
    [write base 96 pointer (Discv5.StoreBE.byteAt value n), plain base 100] ++
    loopTrace base (pointer + 1#64) value n

def copyTrace (base dst src : Address) : List (BitVec 8) → List Access
  | [] => noWrite base [104, 124]
  | byte :: tail =>
    [plain base 104, read base 108 src, write base 112 dst byte, plain base 116, plain base 120] ++
      copyTrace base (dst + 1#64) (src + 1#64) tail

def literal (s : State) : Prop := length s = 1#64 ∧ (s.mem.read8 (src s)).toNat < 128

def headerTrace (base p : Address) (n : BitVec 64) : List Access :=
  let mark := Discv5.RLPHeader.prefixByte n 0x80#64
  if n.toNat ≤ 55 then [plain base 44, write base 48 p mark, plain base 52]
  else noWrite base [56,60,64,68,72,76] ++ [write base 80 p mark, plain base 84] ++
    loopTrace base (p + 1#64) n (lengthBytes n)

def callTrace (s : State) : List Access :=
  let base := s.pc
  let size := length s
  let source := src s
  let dest := dst s
  let byte := s.mem.read8 source
  noWrite base [0, 4] ++
    let first := if size = 1#64 then [read base 8 source, plain base 12, plain base 16] else []
    first ++ if size = 1#64 ∧ byte.toNat < 128 then
      [write base 20 dest byte, plain base 24]
    else noWrite base [28, 32, 36, 40] ++
      headerTrace base dest size ++
        copyTrace base (dest + BitVec.ofNat 64 (header size).length) source (dataBytes s)

end Discv5.RLPBytes.ARM64
