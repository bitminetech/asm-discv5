import Arm64.Trusted.ISA.Semantics
import Models.Discv5LoadBEImage

namespace Discv5.LoadBE.ARM64

open Arm64

/-- Instruction words at the local symbol, in execution-image order. -/
abbrev words := Image.arm64Words

def instructions : List Instr :=
  [.moveWide .W64 .MOVZ (.gpr 2) 0 0,
   .cbz .W64 false (.gpr 1) 20,
   .ldr .W32 .B8 false (.gpr 3) (.PostIndex (.gpr 0) 1),
   .logicalShift .W64 .ORR (.gpr 2) (.gpr 3) (.gpr 2) .LSL 8,
   .addSubImm .W64 .SUB (.gpr 1) (.gpr 1) 1 false,
   .b 0xfffffffffffffff0,
   .logicalShift .W64 .ORR (.gpr 0) .xzr (.gpr 2) .LSL 0,
   .ret (.gpr 30)]

def program (base : BitVec 64) : Program := Program.ofWords base words

/-- The expected words are resident at the addresses where the pinned model fetches them. -/
def ImageLoaded (base : BitVec 64) (memory : Memory) : Prop :=
  ∀ index : Fin 8,
    let pc := base + BitVec.ofNat 64 (4 * index.val)
    pc.toNat % 4 = 0 ∧ memory.canExec pc 4 = true ∧ memory.read32 pc = words[index.val]!

/-- Each observation records the instruction fetch and any data-byte read.
The eight decoded instructions contain no other memory-accessing operation. -/
abbrev Access := BitVec 64 × Option (BitVec 64)

def observe (s : State) (i : Instr) : Access :=
  (s.pc, match i with
    | .ldr _ _ _ _ mode => some (evalAddrMode s mode).1
    | _ => none)

inductive ObservedStep (program : Program) : State → State → Access → Prop
  | exec {s : State} {i : Instr} (running : s.status = .Running)
      (fetched : program.fetchMem s.mem s.pc = some i) (inBody : i ∈ instructions)
      (preserved : (program.evalInst i s).mem = s.mem ∧ (program.evalInst i s).sp = s.sp) :
      ObservedStep program s (program.evalInst i s) (observe s i)

inductive Retires (program : Program) : List Access → State → State → Prop
  | done (state) : Retires program [] state state
  | next {access trace initial after final} :
      ObservedStep program initial after access → Retires program trace after final →
      Retires program (access :: trace) initial final

def roundTrace (base pointer : BitVec 64) : List Access :=
  [(base + 4, none), (base + 8, some pointer), (base + 12, none),
   (base + 16, none), (base + 20, none)]

def returnTrace (base : BitVec 64) : List Access :=
  [(base + 4, none), (base + 24, none), (base + 28, none)]

/-- The complete sequence of fetched addresses and byte reads depends only on public inputs. -/
def loopTrace (base pointer : BitVec 64) : Nat → List Access
  | 0 => returnTrace base
  | n + 1 => roundTrace base pointer ++ loopTrace base (pointer + 1) n

/-- Fetch and input-byte observations over the entire call, including initialization. -/
def callTrace (base pointer : BitVec 64) (n : Nat) : List Access :=
  (base, none) :: loopTrace base pointer n

/-- Bytes from the caller's input extent, in increasing address order. -/
def inputBytes (memory : Memory) (pointer : BitVec 64) : Nat → List UInt8
  | 0 => []
  | n + 1 => UInt8.ofBitVec (memory.read8 pointer) :: inputBytes memory (pointer + 1) n

/-- On an empty input the byte scratch register retains its entry value. -/
def lastByte (previous : BitVec 64) : List UInt8 → BitVec 64
  | [] => previous
  | head :: tail => lastByte (head.toBitVec.zeroExtend 64) tail

structure ScratchResult (initial final : State) (bytes : List UInt8) : Prop where
  count : final.readReg64 (.gpr 1#5) = 0#64
  accumulator : final.readReg64 (.gpr 2#5) = final.readReg64 (.gpr 0#5)
  octet : final.readReg64 (.gpr 3#5) = lastByte (initial.readReg64 (.gpr 3#5)) bytes

/-- All caller-granted data bytes must be readable. There is no readable-byte obligation for an
empty input. -/
def Readable (memory : Memory) (pointer : BitVec 64) (n : Nat) : Prop :=
  ∀ i < n, memory.canRead (pointer + BitVec.ofNat 64 i) 1 = true

def ambient (state : State) : State :=
  { state with regs := RegFile.empty, pc := 0 }

structure Preserves (initial final : State) : Prop where
  ambientEq : ambient final = ambient initial
  otherRegisters : ∀ i : BitVec 5, i ≠ 0#5 → i ≠ 1#5 → i ≠ 2#5 → i ≠ 3#5 →
    final.regs.read i = initial.regs.read i

/-- The independent byte extent and callable machine requirements for an ARM64 invocation.
The caller supplies the readable mapping, aligned stack and valid link register. -/
structure CallEntry (initial : State) (n : Nat) : Prop where
  running : initial.status = .Running
  size : n ≤ 8
  count : initial.readReg64 (.gpr 1#5) = BitVec.ofNat 64 n
  image : ImageLoaded initial.pc initial.mem
  codeExtent : initial.pc.toNat + 32 ≤ 2 ^ 64
  inputExtent : (initial.readReg64 (.gpr 0#5)).toNat + n ≤ 2 ^ 64
  readable : Readable initial.mem (initial.readReg64 (.gpr 0#5)) n
  stackAligned : initial.sp.toNat % 16 = 0
  linkAligned : (initial.readReg64 (.gpr 30#5)).toNat % 4 = 0

end Discv5.LoadBE.ARM64
