import Arm64.Trusted.ISA.Semantics
import Models.Discv5CopyImage
import Models.Discv5ZeroARM64

namespace Discv5.Copy.ARM64
open Arm64

abbrev Addr := BitVec 64
abbrev words := Image.arm64

def compare : Instr := .addSubImm .W64 .SUBS .xzr .x2 8 false
def branchToBytes : Instr := .bCond .CC 20
def loadWord : Instr := .ldr .W64 .X64 false .x3 (.PostIndex .x1 8)
def storeWord : Instr := .str .X64 .x3 (.PostIndex .x0 8)
def subEight : Instr := .addSubImm .W64 .SUB .x2 .x2 8 false
def wordBack : Instr := .b (-20)
def branchToRet : Instr := .cbz .W64 false .x2 20
def loadByte : Instr := .ldr .W32 .B8 false .x3 (.PostIndex .x1 1)
def storeByte : Instr := .str .B8 .x3 (.PostIndex .x0 1)
def subOne : Instr := .addSubImm .W64 .SUB .x2 .x2 1 false
def byteBack : Instr := .b (-16)
def ret : Instr := .ret .lr

def instructions : List Instr :=
  [compare, branchToBytes, loadWord, storeWord, subEight, wordBack,
   branchToRet, loadByte, storeByte, subOne, byteBack, ret]

def program (base : Addr) : Program := Program.ofWords base words [] noSyscalls

def ImageLoaded (base : Addr) (memory : Memory) : Prop :=
  ∀ i : Fin 12,
    let pc := base + BitVec.ofNat 64 (4 * i.val)
    pc.toNat % 4 = 0 ∧ memory.canExec pc 4 = true ∧ memory.read32 pc = words[i.val]!

structure Observation where
  pc : Addr
  instruction : Instr
  read : Option (Addr × Nat) := none
  write : Option (Addr × Nat) := none
  deriving DecidableEq

def observe (s : State) (instruction : Instr) : Observation :=
  match instruction with
  | .ldr .W64 .X64 false .x3 (.PostIndex .x1 8) => ⟨s.pc, instruction, some (s.readReg64 .x1, 8), none⟩
  | .ldr .W32 .B8 false .x3 (.PostIndex .x1 1) => ⟨s.pc, instruction, some (s.readReg64 .x1, 1), none⟩
  | .str .X64 .x3 (.PostIndex .x0 8) => ⟨s.pc, instruction, none, some (s.readReg64 .x0, 8)⟩
  | .str .B8 .x3 (.PostIndex .x0 1) => ⟨s.pc, instruction, none, some (s.readReg64 .x0, 1)⟩
  | _ => ⟨s.pc, instruction, none, none⟩

inductive Replay (base returnPC : Addr) : State → List Observation → State → Prop where
  | done (s : State) : Replay base returnPC s [] s
  | next {s final : State} {i : Instr} {trace : List Observation} :
      s.status = .Running → s.pc ≠ returnPC →
      (program base).fetchMem s.mem s.pc = some i →
      Replay base returnPC ((program base).evalInst i s) trace final →
      Replay base returnPC s (observe s i :: trace) final

def wordSites (base dst src : Addr) : List Observation :=
  [⟨base, compare, none, none⟩, ⟨base + 4, branchToBytes, none, none⟩,
   ⟨base + 8, loadWord, some (src, 8), none⟩, ⟨base + 12, storeWord, none, some (dst, 8)⟩,
   ⟨base + 16, subEight, none, none⟩, ⟨base + 20, wordBack, none, none⟩]

def byteSites (base dst src : Addr) : List Observation :=
  [⟨base + 24, branchToRet, none, none⟩, ⟨base + 28, loadByte, some (src, 1), none⟩,
   ⟨base + 32, storeByte, none, some (dst, 1)⟩, ⟨base + 36, subOne, none, none⟩,
   ⟨base + 40, byteBack, none, none⟩]

def wordTrace (base dst src : Addr) : Nat → List Observation
  | 0 => [⟨base, compare, none, none⟩, ⟨base + 4, branchToBytes, none, none⟩]
  | n + 1 => wordSites base dst src ++ wordTrace base (dst + 8) (src + 8) n

def byteTrace (base dst src : Addr) : Nat → List Observation
  | 0 => [⟨base + 24, branchToRet, none, none⟩, ⟨base + 44, ret, none, none⟩]
  | n + 1 => byteSites base dst src ++ byteTrace base (dst + 1) (src + 1) n

def callTrace (base dst src : Addr) (n : Nat) : List Observation :=
  let delta := BitVec.ofNat 64 (8 * (n / 8))
  wordTrace base dst src (n / 8) ++ byteTrace base (dst + delta) (src + delta) (n % 8)

def readBytes (m : Memory) (src : Addr) : Nat → List (BitVec 8)
  | 0 => []
  | n + 1 => m.read8 src :: readBytes m (src + 1) n

abbrev Within := Discv5.Zero.ARM64.Within

structure Live (base continuation : Addr) (s : State) : Prop where
  image : ImageLoaded base s.mem
  running : s.status = .Running
  returnSeparate : ¬ Within base 48 continuation

structure Cursor (base continuation : Addr) (s : State) (remaining : Nat) : Prop where
  live : Live base continuation s
  count : (s.readReg64 .x2).toNat = remaining
  writable : s.mem.canWrite (s.readReg64 .x0) remaining = true
  readable : s.mem.canRead (s.readReg64 .x1) remaining = true
  codeSeparate : ∀ a, Within base 48 a → ¬ Within (s.readReg64 .x0) remaining a
  buffersSeparate : ∀ a, Within (s.readReg64 .x1) remaining a → ¬ Within (s.readReg64 .x0) remaining a

def patch (s : State) (a : Addr) (b : BitVec 8) : State :=
  s.setMem (s.mem.write8 a b)

def kept (s : State) : State :=
  { s with
    pc := 0
    pstate := default
    mem := Memory.empty
    regs := ⟨fun i => if i = 0#5 ∨ i = 1#5 ∨ i = 2#5 ∨ i = 3#5 then 0 else s.regs.read i⟩ }

end Discv5.Copy.ARM64
