import Arm64.Trusted.ISA.Semantics
import Models.Discv5RLPHeaderImage
import Reference.Discv5RLPHeader
import Proofs.Baseline

namespace Discv5.RLPHeader.ARM64

open Arm64 Discv5.Baseline

abbrev words := Image.arm64Words

def instructions : List Instr :=
  [.addSubImm .W64 .SUBS .xzr .x1 55 false,
   .bCond .HI 16,
   .addSubShift .W64 .ADD .x2 .x2 .x1 .LSL 0,
   .str .B8 .x2 (.PostIndex .x0 1),
   .ret .lr,
   .dataProc1 .W64 .CLZ .x3 .x1,
   .moveWide .W64 .MOVZ .x4 64 0,
   .addSubShift .W64 .SUB .x4 .x4 .x3 .LSL 0,
   .addSubImm .W64 .ADD .x4 .x4 7 false,
   .bitfield .W64 .UBFM .x4 .x4 3 63,
   .addSubImm .W64 .ADD .x2 .x2 55 false,
   .addSubShift .W64 .ADD .x2 .x2 .x4 .LSL 0,
   .str .B8 .x2 (.PostIndex .x0 1),
   .bitfield .W64 .UBFM .x5 .x4 61 60,
   .addSubImm .W64 .SUB .x5 .x5 8 false,
   .dataProc2 .W64 .LSRV .x6 .x1 .x5,
   .str .B8 .x6 (.PostIndex .x0 1),
   .cbz .W64 true .x5 (-12),
   .ret .lr]

def program (base : Address) : Program := Program.ofWords base words

def ImageLoaded (base : Address) (memory : Memory) : Prop :=
  ∀ i : Fin 19,
    let address := base + BitVec.ofNat 64 (4 * i.val)
    address.toNat % 4 = 0 ∧ memory.canExec address 4 = true ∧ memory.read32 address = words[i.val]!

def length (s : State) : BitVec 64 := s.readReg64 .x1
def tag (s : State) : BitVec 64 := s.readReg64 .x2
def result (s : State) : List (BitVec 8) := reference (length s) (tag s)
def output (s : State) : Region := ⟨s.readReg64 .x0, (result s).length⟩
def code (s : State) : Region := ⟨s.pc, 76⟩
def continuation (s : State) : Address := s.readReg64 .lr

/-- The caller must grant an exclusive writable extent for the complete header before
entry. The ABI returns the next output pointer and does not take a capacity argument.
The tag must select one of the two supported RLP header types. The executable mapping and
the output loan retain their permissions and lifetime until return. -/
structure Entry (s : State) : Prop where
  running : s.status = .Running
  loaded : ImageLoaded s.pc s.mem
  validTag : ValidBase (tag s)
  outputExtent : (output s).Valid
  pointerNoWrap : (output s).base.toNat + (output s).size < 2 ^ 64
  codeExtent : (code s).Valid
  codeDisjoint : (code s).Disjoint (output s)
  writable : ∀ i < (output s).size,
    s.mem.canWrite ((output s).base + BitVec.ofNat 64 i) 1 = true
  stackAligned : s.sp.toNat % 16 = 0
  linkAligned : (continuation s).toNat % 4 = 0
  linkOutside : ¬ (code s).Contains (continuation s)
  linkExecutable : s.mem.canExec (continuation s) 4 = true

structure Access where
  pc : Address
  write : Option (Address × BitVec 8)
  deriving DecidableEq

def observe (instruction : Instr) (s : State) : Access :=
  ⟨s.pc, match instruction with
    | .str .B8 reg (.PostIndex .x0 _) => some (s.readReg64 .x0, (s.readReg64 reg).truncate 8)
    | _ => none⟩

def preservedEnv (s : State) : State :=
  { s with pc := 0, mem := Memory.empty, regs := RegFile.empty, pstate := PState.zero }

def ProtectedRegisters (s t : State) : Prop :=
  ∀ i : BitVec 5, i = 1#5 ∨ 7 ≤ i.toNat → t.regs.read i = s.regs.read i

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

def noWrite (base : Address) (offsets : List Nat) : List Access :=
  offsets.map (fun off => ⟨base + BitVec.ofNat 64 off, none⟩)

def loopTrace (base pointer : Address) (value : BitVec 64) : Nat → List Access
  | 0 => noWrite base [72]
  | n + 1 => noWrite base [56, 60] ++
    [⟨base + 64, some (pointer, Discv5.StoreBE.byteAt value n)⟩, ⟨base + 68, none⟩] ++
    loopTrace base (pointer + 1#64) value n

def callTrace (s : State) : List Access :=
  let base := s.pc
  let pointer := s.readReg64 .x0
  let value := length s
  let mark := prefixByte value (tag s)
  noWrite base [0, 4] ++
    if value.toNat ≤ 55 then noWrite base [8] ++ [⟨base + 12, some (pointer, mark)⟩, ⟨base + 16, none⟩]
    else noWrite base [20, 24, 28, 32, 36, 40, 44] ++
      [⟨base + 48, some (pointer, mark)⟩, ⟨base + 52, none⟩] ++
      loopTrace base (pointer + 1#64) value (lengthBytes value)

end Discv5.RLPHeader.ARM64
