import Arm64.Trusted.ISA.Semantics
import Models.Discv5StoreBEImage

namespace Discv5.StoreBE.ARM64

open Arm64

def instructions : List Instr :=
  [.bitfield .W64 .UBFM .x3 .x2 61 60,
   .cbz .W64 false .x3 20,
   .addSubImm .W64 .SUB .x3 .x3 8 false,
   .dataProc2 .W64 .LSRV .x4 .x1 .x3,
   .str .B8 .x4 (.PostIndex .x0 1),
   .b (-16),
   .ret .lr]

theorem image_decode : Image.arm64.map decode = instructions.map some := by
  decide +kernel

def program (base : BitVec 64) : Program :=
  Program.ofWords base Image.arm64 [] noSyscalls

/-- The loader provides executable, aligned words in target memory. -/
def HasImage (base : BitVec 64) (memory : Memory) : Prop :=
  ∀ i : Fin Image.arm64.length,
    let address := base + BitVec.ofNat 64 (4 * i.val)
    address.toNat % 4 = 0 ∧ memory.canExec address 4 = true ∧
    memory.read32 address = Image.arm64[i.val]

/-- The architectural observation of one fetched instruction. The leaf has a
single data-memory opcode, a byte store with post-increment of X0. -/
structure Observation where
  fetch : BitVec 64
  write : Option (BitVec 64)
  leaf : Bool
  granted : Bool
  deriving DecidableEq

def observedWrite (s : State) : Instr → Option (BitVec 64)
  | .str .B8 .x4 (.PostIndex .x0 1) => some (s.readReg64 .x0)
  | _ => none

def observation (prog : Program) (s : State) : Observation :=
  let fetched := prog.fetchMem s.mem s.pc
  let write := fetched.bind (observedWrite s)
  ⟨s.pc, write, fetched.any (fun inst => instructions.contains inst),
    s.mem.canExec s.pc 4 && write.all (fun a => s.mem.canWrite a 1)⟩

/-- Exact step count and observations along a replayed machine path. -/
inductive Retires (prog : Program) : Nat → List Observation → State → State → Prop where
  | refl (s : State) : Retires prog 0 [] s s
  | step {s t final : State} {n : Nat} {trace : List Observation} :
      Step prog s t → Retires prog n trace t final →
      Retires prog (n + 1) (observation prog s :: trace) s final

def storeSite (base pointer : BitVec 64) : List Observation :=
  [⟨base + 4#64, none, true, true⟩, ⟨base + 8#64, none, true, true⟩, ⟨base + 12#64, none, true, true⟩,
   ⟨base + 16#64, some pointer, true, true⟩, ⟨base + 20#64, none, true, true⟩]

def returnSites (base : BitVec 64) : List Observation :=
  [⟨base + 4#64, none, true, true⟩, ⟨base + 24#64, none, true, true⟩]

def loopTrace (base : BitVec 64) : Nat → BitVec 64 → List Observation
  | 0, _ => returnSites base
  | n + 1, pointer => storeSite base pointer ++ loopTrace base n (pointer + 1#64)

/-- Fetch and write addresses depend only on the entry location, output
pointer, and number of bytes. There are no data-memory reads. -/
def publicTrace (base pointer : BitVec 64) (n : Nat) : List Observation :=
  ⟨base, none, true, true⟩ :: loopTrace base n pointer

/-- Output bytes are writable and separate from all seven
instruction words. Only the byte addresses within the caller's span occur here. -/
def OutputGrant (base pointer : BitVec 64) (m : Memory) (n : Nat) : Prop :=
  ∀ i, i < n →
    let address := pointer + BitVec.ofNat 64 i
    m.canWrite address 1 = true ∧
      ∀ j, j < 28 → address ≠ base + BitVec.ofNat 64 j

/-- The state outside the three writable integer registers, memory and
instruction pointer. It includes both the full remaining architectural state
and the modeled environment state. -/
def keptState (s : State) : State :=
  { s with pc := 0, mem := Memory.empty, regs := ⟨fun i =>
      if i = 0#5 ∨ i = 3#5 ∨ i = 4#5 then 0 else s.regs.read i⟩ }

end Discv5.StoreBE.ARM64
