import Arm64.Trusted.ISA.Semantics
import Models.Discv5ItemUIntImage
import Models.Discv5LoadBEARM64
import Models.Discv5CopyARM64
import Reference.Discv5ItemUInt
import Proofs.Baseline

namespace Discv5.ItemUInt.ARM64

open Arm64 Discv5.Baseline

abbrev words := Image.arm64Words
private abbrev r : BitVec 5 → Reg := .gpr

def instructions : List Instr :=
  [.logicalShift .W64 .ORR .x2 .xzr .x1 .LSL 0,
   .moveWide .W64 .MOVZ .x1 0 0,
   .cbz .W64 false .x2 80,
   .ldr .W64 .X64 false (r 9) (.Offset .x2 0),
   .addSubImm .W64 .SUBS .xzr (r 9) 1 false,
   .bCond .NE 68,
   .ldr .W64 .X64 false (r 10) (.Offset .x2 16),
   .addSubImm .W64 .SUBS .xzr (r 10) 8 false,
   .bCond .HI 56,
   .ldr .W64 .X64 false (r 11) (.Offset .x2 8),
   .moveWide .W64 .MOVZ (r 12) 9408 0,
   .addSubShift .W64 .ADD (r 12) .x0 (r 12) .LSL 0,
   .addSubShift .W64 .ADD (r 12) (r 12) (r 11) .LSL 0,
   .moveWide .W64 .MOVZ .x0 0 0,
   .cbz .W64 false (r 10) 28,
   .ldr .W32 .B8 false (r 13) (.Offset (r 12) 0),
   .cbz .W32 false (r 13) 24,
   .ldr .W32 .B8 false (r 13) (.PostIndex (r 12) 1),
   .logicalShift .W64 .ORR .x0 (r 13) .x0 .LSL 8,
   .addSubImm .W64 .SUBS (r 10) (r 10) 1 false,
   .bCond .NE (-12),
   .moveWide .W64 .MOVZ .x1 1 0,
   .ret .lr]

def program (base : Address) : Program := Program.ofWords base words

def ImageLoaded (base : Address) (memory : Memory) : Prop :=
  ∀ i : Fin 23,
    let address := base + BitVec.ofNat 64 (4 * i.val)
    address.toNat % 4 = 0 ∧ memory.canExec address 4 = true ∧ memory.read32 address = words[i.val]!

abbrev item (s : State) := s.readReg64 .x1
abbrev scratch (s : State) := s.readReg64 .x0
abbrev link (s : State) := s.readReg64 .lr
abbrev kind (s : State) := s.mem.read64 (item s)
abbrev length (s : State) := s.mem.read64 (item s + 16#64)
abbrev payloadOffset (s : State) := s.mem.read64 (item s + 8#64)
def payloadAddress (s : State) : Address := scratch s + 9408#64 + payloadOffset s
abbrev payload (s : State) := Discv5.Copy.ARM64.readBytes s.mem (payloadAddress s) (length s).toNat
def result (s : State) : Option (BitVec 64) :=
  reference (if item s = 0#64 then none else some ⟨kind s, length s, payload s⟩)

def returnedValue (s : State) : Address :=
  if item s = 0#64 ∨ kind s ≠ 1#64 ∨ 8 < (length s).toNat then scratch s
  else (result s).getD 0

def returnedStatus (s : State) : Address :=
  if (result s).isSome then 1#64 else 0#64

def code (s : State) : Region := ⟨s.pc, 92⟩
def itemRegion (s : State) : Region := ⟨item s, 24⟩
def dataRegion (s : State) : Region := ⟨payloadAddress s, (length s).toNat⟩
def parsedBytes (s : State) : Prop := item s ≠ 0#64 ∧ kind s = 1#64 ∧ (length s).toNat ≤ 8

/-- A present item is a readable parsed descriptor. When it describes an accepted
length, the parser supplies the actual payload extent within the scratch buffer.
The established grants stay live and their bytes stable for the duration of the call. -/
structure Entry (s : State) : Prop where
  running : s.status = .Running
  loaded : ImageLoaded s.pc s.mem
  codeExtent : (code s).Valid
  itemExtent : item s ≠ 0#64 → (itemRegion s).Valid
  kindReadable : item s ≠ 0#64 → s.mem.canRead (item s) 8 = true
  lengthReadable : item s ≠ 0#64 → kind s = 1#64 → s.mem.canRead (item s + 16#64) 8 = true
  offsetReadable : parsedBytes s → s.mem.canRead (item s + 8#64) 8 = true
  payloadNoWrap : parsedBytes s → (length s).toNat > 0 →
    (scratch s).toNat + 9408 + (payloadOffset s).toNat + (length s).toNat ≤ 2^64
  inputReadable : parsedBytes s → ∀ i < (dataRegion s).size,
    s.mem.canRead (payloadAddress s + BitVec.ofNat 64 i) 1 = true
  stackAligned : s.sp.toNat % 16 = 0
  linkOutside : ¬(code s).Contains (link s)
  linkAligned : (link s).toNat % 4 = 0
  linkExecutable : s.mem.canExec (link s) 4 = true

structure Access where
  pc : Address
  read : Option (Address × Nat)
  deriving DecidableEq

def observe (i : Instr) (s : State) : Access :=
  ⟨s.pc, match i with
    | .ldr _ w _ _ mode => some ((evalAddrMode s mode).1, w.bytes)
    | _ => none⟩

def kept (s : State) : State :=
  { s with pc := 0, regs := RegFile.empty, pstate := PState.zero }

structure Preserves (s t : State) : Prop where
  ambient : kept t = kept s
  registers : ∀ i : BitVec 5, i.toNat ≠ 0 → i.toNat ≠ 1 → i.toNat ≠ 2 →
    (i.toNat < 9 ∨ 13 < i.toNat) → t.regs.read i = s.regs.read i

inductive Retires (base : Address) : State → List Access → State → Prop
  | done (s : State) : Retires base s [] s
  | next {s t final : State} {tail : List Access} (i : Instr)
      (live : s.status = .Running) (fetched : (program base).fetchMem s.mem s.pc = some i)
      (member : i ∈ instructions) (step : (program base).evalInst i s = t)
      (preserves : Preserves s t) (rest : Retires base t tail final) :
    Retires base s (observe i s :: tail) final

def plain (base : Address) (offset : Nat) : Access := ⟨base + BitVec.ofNat 64 offset, none⟩
def read (base : Address) (offset : Nat) (address : Address) (width : Nat) : Access :=
  ⟨base + BitVec.ofNat 64 offset, some (address,width)⟩

def loopTrace (base pointer : Address) : Nat → List Access
  | 0 => [plain base 84, plain base 88]
  | n + 1 =>
    [read base 68 pointer 1, plain base 72, plain base 76, plain base 80] ++
      loopTrace base (pointer + 1#64) n

def callTrace (s : State) : List Access :=
  let b := s.pc
  [plain b 0, plain b 4, plain b 8] ++
    if item s = 0#64 then [plain b 88]
    else [read b 12 (item s) 8, plain b 16, plain b 20] ++
      if kind s ≠ 1#64 then [plain b 88]
      else [read b 24 (item s + 16#64) 8, plain b 28, plain b 32] ++
        if 8 < (length s).toNat then [plain b 88]
        else [read b 36 (item s + 8#64) 8, plain b 40, plain b 44, plain b 48, plain b 52, plain b 56] ++
          if length s = 0#64 then [plain b 84, plain b 88]
          else [read b 60 (payloadAddress s) 1, plain b 64] ++
            if s.mem.read8 (payloadAddress s) = 0#8 then [plain b 88]
            else loopTrace b (payloadAddress s) (length s).toNat

end Discv5.ItemUInt.ARM64
