import Arm64.Trusted.ISA.Semantics
import Models.Discv5LogDistanceImage
import Reference.Discv5LogDistance
import Proofs.Baseline

namespace Discv5.LogDistance.ARM64

open Arm64 Discv5.Baseline

abbrev words := Image.arm64Words

def instructions : List Instr :=
  [.moveWide .W64 .MOVZ (.gpr 4) 256 0,
   .moveWide .W64 .MOVZ (.gpr 5) 0 0,
   .ldr .W64 .X64 false (.gpr 2) (.RegOffset (.gpr 0) (.gpr 5) .UXTX 0),
   .ldr .W64 .X64 false (.gpr 3) (.RegOffset (.gpr 1) (.gpr 5) .UXTX 0),
   .logicalShift .W64 .EOR (.gpr 2) (.gpr 2) (.gpr 3) .LSL 0,
   .dataProc1 .W64 .REV (.gpr 2) (.gpr 2),
   .cbz .W64 true (.gpr 2) 28,
   .addSubImm .W64 .SUB (.gpr 4) (.gpr 4) 64 false,
   .addSubImm .W64 .ADD (.gpr 5) (.gpr 5) 8 false,
   .addSubImm .W64 .SUBS .xzr (.gpr 5) 32 false,
   .bCond .CC 0xffffffffffffffe0,
   .moveWide .W64 .MOVZ (.gpr 0) 0 0,
   .ret (.gpr 30),
   .dataProc1 .W64 .CLZ (.gpr 2) (.gpr 2),
   .addSubShift .W64 .SUB (.gpr 0) (.gpr 4) (.gpr 2) .LSL 0,
   .ret (.gpr 30)]

def program (base : Address) : Program := Program.ofWords base words

def ImageLoaded (base : Address) (memory : Memory) : Prop :=
  ∀ i : Fin 16,
    let addr := base + BitVec.ofNat 64 (4 * i.val)
    addr.toNat % 4 = 0 ∧ memory.canExec addr 4 = true ∧ memory.read32 addr = words[i.val]!

def idWord (memory : Memory) (addr : Address) (index : Nat) : BitVec 64 :=
  rev64 (memory.read64 (addr + BitVec.ofNat 64 (8 * index)))

def readNodeId (memory : Memory) (addr : Address) : NodeId :=
  idWord memory addr 0 ++ (idWord memory addr 1 ++ (idWord memory addr 2 ++ idWord memory addr 3))

def roundWord (memory : Memory) (a b : Address) (index : Nat) : BitVec 64 :=
  idWord memory a index ^^^ idWord memory b index

def wordDistance (word : Nat → BitVec 64) : Nat → Nat → Nat
  | _, 0 => 0
  | i, n + 1 =>
    if word i = 0#64 then wordDistance word (i + 1) n else 64 * n + bitLength (word i)

def code (s : State) : Region := ⟨s.pc, 64⟩
def leftBuffer (s : State) : Region := ⟨s.readReg64 (.gpr 0#5), 32⟩
def rightBuffer (s : State) : Region := ⟨s.readReg64 (.gpr 1#5), 32⟩
def continuation (s : State) : Address := s.readReg64 (.gpr 30#5)

/-- Inputs are stable readable node IDs supplied in network byte order. The loader places
the exact A64 symbol, and the caller supplies AAPCS64 alignment and an executable continuation. -/
structure Entry (s : State) : Prop where
  live : s.status = .Running
  loaded : ImageLoaded s.pc s.mem
  codeExtent : (code s).Valid
  leftExtent : (leftBuffer s).Valid
  rightExtent : (rightBuffer s).Valid
  leftReadable : ∀ i < 4,
    s.mem.canRead ((leftBuffer s).base + BitVec.ofNat 64 (8 * i)) 8 = true
  rightReadable : ∀ i < 4,
    s.mem.canRead ((rightBuffer s).base + BitVec.ofNat 64 (8 * i)) 8 = true
  leftAligned : (leftBuffer s).base.toNat % 8 = 0
  rightAligned : (rightBuffer s).base.toNat % 8 = 0
  stackAligned : s.sp.toNat % 16 = 0
  returnOutside : ¬ (code s).Contains (continuation s)
  returnAligned : (continuation s).toNat % 4 = 0
  returnExec : s.mem.canExec (continuation s) 4 = true

abbrev Access := Address × Option (Address × Nat)

def observe (instruction : Instr) (s : State) : Access :=
  (s.pc, match instruction with
    | .ldr _ .X64 _ _ mode => some ((evalAddrMode s mode).1, 8)
    | _ => none)

def protectedState (s : State) : State :=
  { s with pc := 0, regs := RegFile.empty, pstate := PState.zero }

structure Preserves (s t : State) : Prop where
  ambient : protectedState t = protectedState s
  registers : ∀ i : BitVec 5, i ≠ 0#5 → i ≠ 2#5 → i ≠ 3#5 → i ≠ 4#5 → i ≠ 5#5 →
    t.regs.read i = s.regs.read i

inductive Retires (base : Address) : State → List Access → State → Prop
  | done (s : State) : Retires base s [] s
  | next {s t final : State} {tail : List Access} (i : Instr)
      (live : s.status = .Running) (fetched : (program base).fetchMem s.mem s.pc = some i)
      (inside : i ∈ instructions)
      (step : (program base).evalInst i s = t) (preserves : Preserves s t)
      (rest : Retires base t tail final) :
      Retires base s (observe i s :: tail) final

def scanTrace (base a b : Address) (i : Nat) : List Access :=
  let δ := BitVec.ofNat 64 (8 * i)
  [(base + 8, some (a + δ, 8)), (base + 12, some (b + δ, 8)), (base + 16, none),
    (base + 20, none), (base + 24, none)]

def missTrace (base : Address) : List Access :=
  [(base + 28, none), (base + 32, none), (base + 36, none), (base + 40, none)]

def hitTrace (base : Address) : List Access :=
  [(base + 52, none), (base + 56, none), (base + 60, none)]

def zeroTrace (base : Address) : List Access :=
  [(base + 44, none), (base + 48, none)]

def loopTrace (base a b : Address) (word : Nat → BitVec 64) : Nat → Nat → List Access
  | _, 0 => zeroTrace base
  | i, n + 1 => scanTrace base a b i ++
    (if word i = 0#64 then missTrace base ++ loopTrace base a b word (i + 1) n
      else hitTrace base)

def callTrace (s : State) : List Access :=
  (s.pc, none) :: (s.pc + 4, none) :: loopTrace s.pc (leftBuffer s).base (rightBuffer s).base
    (roundWord s.mem (leftBuffer s).base (rightBuffer s).base) 0 4

end Discv5.LogDistance.ARM64
