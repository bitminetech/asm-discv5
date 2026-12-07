import Arm64.Trusted.ISA.Semantics

namespace Discv5.Zero.ARM64

open Arm64

abbrev Addr := BitVec 64

def words : List (BitVec 32) :=
  [0xf100203f, 0x54000083, 0xf800841f, 0xd1002021, 0x17fffffc,
   0xb4000081, 0x3800141f, 0xd1000421, 0x17fffffd, 0xd65f03c0]

def compare : Instr := .addSubImm .W64 .SUBS .xzr .x1 8 false
def branchToBytes : Instr := .bCond .CC 16
def storeWord : Instr := .str .X64 .xzr (.PostIndex .x0 8)
def subEight : Instr := .addSubImm .W64 .SUB .x1 .x1 8 false
def wordBack : Instr := .b (-16)
def branchToRet : Instr := .cbz .W64 false .x1 16
def storeByte : Instr := .str .B8 .xzr (.PostIndex .x0 1)
def subOne : Instr := .addSubImm .W64 .SUB .x1 .x1 1 false
def byteBack : Instr := .b (-12)
def ret : Instr := .ret .lr

def instructions : List Instr :=
  [compare, branchToBytes, storeWord, subEight, wordBack,
   branchToRet, storeByte, subOne, byteBack, ret]

def program (base : Addr) : Program := Program.ofWords base words [] noSyscalls

def ImageLoaded (base : Addr) (memory : Memory) : Prop :=
  ∀ i : Fin 10,
    let pc := base + BitVec.ofNat 64 (4 * i.val)
    pc.toNat % 4 = 0 ∧ memory.canExec pc 4 = true ∧ memory.read32 pc = words[i.val]!

structure Observation where
  pc : Addr
  instruction : Instr
  write : Option (Addr × Nat) := none
  deriving DecidableEq

def observe (s : State) (instruction : Instr) : Observation :=
  match instruction with
  | .str .X64 .xzr (.PostIndex .x0 8) => ⟨s.pc, instruction, some (s.readReg64 .x0, 8)⟩
  | .str .B8 .xzr (.PostIndex .x0 1) => ⟨s.pc, instruction, some (s.readReg64 .x0, 1)⟩
  | _ => ⟨s.pc, instruction, none⟩

inductive Replay (base returnPC : Addr) : State → List Observation → State → Prop where
  | done (s : State) : Replay base returnPC s [] s
  | next {s final : State} {i : Instr} {trace : List Observation} :
      s.status = .Running → s.pc ≠ returnPC →
      (program base).fetchMem s.mem s.pc = some i →
      Replay base returnPC ((program base).evalInst i s) trace final →
      Replay base returnPC s (observe s i :: trace) final

def wordSites (base dst : Addr) : List Observation :=
  [⟨base, compare, none⟩, ⟨base + 4, branchToBytes, none⟩, ⟨base + 8, storeWord, some (dst, 8)⟩,
   ⟨base + 12, subEight, none⟩, ⟨base + 16, wordBack, none⟩]

def byteSites (base dst : Addr) : List Observation :=
  [⟨base + 20, branchToRet, none⟩, ⟨base + 24, storeByte, some (dst, 1)⟩,
   ⟨base + 28, subOne, none⟩, ⟨base + 32, byteBack, none⟩]

def wordTrace (base : Addr) (dst : Addr) : Nat → List Observation
  | 0 => [⟨base, compare, none⟩, ⟨base + 4, branchToBytes, none⟩]
  | n + 1 => wordSites base dst ++ wordTrace base (dst + 8) n

def byteTrace (base : Addr) (dst : Addr) : Nat → List Observation
  | 0 => [⟨base + 20, branchToRet, none⟩, ⟨base + 36, ret, none⟩]
  | n + 1 => byteSites base dst ++ byteTrace base (dst + 1) n

def callTrace (base dst : Addr) (n : Nat) : List Observation :=
  wordTrace base dst (n / 8) ++ byteTrace base (dst + BitVec.ofNat 64 (8 * (n / 8))) (n % 8)

def fill (m : Memory) (dst : Addr) (n : Nat) : Memory :=
  m.writeBytes dst (List.replicate n 0)

def Within (base : Addr) (width : Nat) (a : Addr) : Prop :=
  ∃ offset < width, a = base + BitVec.ofNat 64 offset

def Away (base dst : Addr) (n : Nat) : Prop :=
  ∀ a, Within base 40 a → ¬ Within dst n a

structure Live (base continuation : Addr) (s : State) : Prop where
  image : ImageLoaded base s.mem
  running : s.status = .Running
  returnSeparate : ¬ Within base 40 continuation

structure Cursor (base continuation : Addr) (s : State) (remaining : Nat) : Prop where
  live : Live base continuation s
  count : (s.readReg64 .x1).toNat = remaining
  writable : s.mem.canWrite (s.readReg64 .x0) remaining = true
  disjoint : Away base (s.readReg64 .x0) remaining

def patch (s : State) (a : Addr) (b : BitVec 8) : State :=
  s.setMem (s.mem.write8 a b)

def kept (s : State) : State :=
  { s with
    pc := 0
    pstate := default
    mem := Memory.empty
    regs := ⟨fun i => if i = 0#5 ∨ i = 1#5 then 0 else s.regs.read i⟩ }

end Discv5.Zero.ARM64
