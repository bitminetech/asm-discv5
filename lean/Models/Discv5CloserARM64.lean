import Arm64.Trusted.ISA.Semantics
import Models.Discv5CloserImage
import Proofs.Baseline
import Reference.Discv5Closer

namespace Discv5.Model.Closer.ARM64

open Arm64 Discv5.Baseline

def offset (i : Nat) : Address := BitVec.ofNat 64 (8 * i)

def word (memory : Memory) (base : Address) (index : Nat) : BitVec 64 :=
  rev64 (memory.read64 (base + offset index))

def readable (s : State) (base : Address) : Prop :=
  ∀ i < 4, s.mem.canRead (base + offset i) 8 = true

def instructions : List Instr :=
  [.moveWide .W64 .MOVZ (.gpr 3) 0 0,
   .ldr .W64 .X64 false (.gpr 4) (.RegOffset (.gpr 0) (.gpr 3) .UXTX 0),
   .ldr .W64 .X64 false (.gpr 5) (.RegOffset (.gpr 1) (.gpr 3) .UXTX 0),
   .ldr .W64 .X64 false (.gpr 6) (.RegOffset (.gpr 2) (.gpr 3) .UXTX 0),
   .logicalShift .W64 .EOR (.gpr 4) (.gpr 4) (.gpr 6) .LSL 0,
   .logicalShift .W64 .EOR (.gpr 5) (.gpr 5) (.gpr 6) .LSL 0,
   .dataProc1 .W64 .REV (.gpr 4) (.gpr 4),
   .dataProc1 .W64 .REV (.gpr 5) (.gpr 5),
   .addSubShift .W64 .SUBS .xzr (.gpr 4) (.gpr 5) .LSL 0,
   .bCond .NE 24,
   .addSubImm .W64 .ADD (.gpr 3) (.gpr 3) 8 false,
   .addSubImm .W64 .SUBS .xzr (.gpr 3) 32 false,
   .bCond .CC (-44#64),
   .moveWide .W64 .MOVZ (.gpr 0) 0 0,
   .ret (.gpr 30),
   .condSelect .W64 .CSINC (.gpr 0) .xzr .xzr .CS,
   .ret (.gpr 30)]

def program (base : Address) : Program :=
  Program.ofWords base Image.arm64Words [] noSyscalls

def sitePC (base : Address) (site : Fin 17) : Address :=
  base + BitVec.ofNat 64 (4 * site.val)

def ImageLoaded (base : Address) (memory : Memory) : Prop :=
  ∀ site : Fin 17,
    let address := sitePC base site
    address.toNat % 4 = 0 ∧ memory.canExec address 4 = true ∧
      memory.read32 address = Image.arm64Words[site.val]!

abbrev Observation := Address × Option (Address × Nat)

def observe (instruction : Instr) (s : State) : Observation :=
  (s.pc, match instruction with
    | .ldr .W64 .X64 false _ address => some ((evalAddrMode s address).1, 8)
    | _ => none)

inductive Replay (base : Address) : State → List Observation → State → Prop where
  | done (s : State) : Replay base s [] s
  | next {s final : State} {tail : List Observation} (site : Fin 17)
      (here : s.pc = sitePC base site) (live : s.status = .Running)
      (fetch : (program base).fetchMem s.mem s.pc = some instructions[site.val]!)
      (rest : Replay base ((program base).evalInst instructions[site.val]! s) tail final) :
      Replay base s (observe instructions[site.val]! s :: tail) final

def ambient (s : State) : State :=
  { s with pc := 0, regs := RegFile.empty, pstate := PState.zero }

def clobbered (i : BitVec 5) : Prop := i = 0 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6

structure Preserves (initial final : State) : Prop where
  ambientEq : ambient final = ambient initial
  registers : ∀ i : BitVec 5, ¬ clobbered i → final.regs.read i = initial.regs.read i

def scanTrace (base a b target : Address) (i : Nat) : List Observation :=
  [(base + 4, some (a + offset i, 8)), (base + 8, some (b + offset i, 8)),
   (base + 12, some (target + offset i, 8)), (base + 16, none), (base + 20, none),
   (base + 24, none), (base + 28, none), (base + 32, none), (base + 36, none)]

def advanceTrace (base : Address) : List Observation :=
  [(base + 40, none), (base + 44, none), (base + 48, none)]

def equalTrace (base : Address) : List Observation := [(base + 52, none), (base + 56, none)]
def unequalTrace (base : Address) : List Observation := [(base + 60, none), (base + 64, none)]

/-- The trace depends on which public candidate word first differs. The target
address is public, while the words stored there need not be public. -/
def loopTrace (base a b target : Address) (left right : Nat → BitVec 64) :
    Nat → Nat → List Observation
  | _, 0 => equalTrace base
  | i, n + 1 => scanTrace base a b target i ++
    if left i = right i then advanceTrace base ++ loopTrace base a b target left right (i + 1) n
    else unequalTrace base

def callTrace (base a b target : Address) (memory : Memory) : List Observation :=
  (base, none) :: loopTrace base a b target (word memory a) (word memory b) 0 4

end Discv5.Model.Closer.ARM64
