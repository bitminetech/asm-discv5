import Models.Discv5LoadBEARM64
import Reference.Discv5LoadBE
import Proofs.Baseline

namespace Discv5.LoadBE.ARM64

open Arm64
open Discv5.Baseline

def borrowed (initial : State) (n : Nat) : Region :=
  ⟨initial.readReg64 (.gpr 0#5), n⟩

def code (initial : State) : Region :=
  ⟨initial.pc, 32⟩

def continuation (initial : State) : Address :=
  initial.readReg64 (.gpr 30#5)

/-- The loader supplies the exact executable image and the caller supplies a live byte loan,
AAPCS64 stack alignment and an executable continuation outside this symbol. The extent comes
from the caller's ownership and lifetime grant, independent of any byte in the loan. There is no
byte-address alignment restriction. The zero-length call needs no readable byte. -/
structure Entry (initial : State) (n : Nat) : Prop extends CallEntry initial n where
  returnsOutside : ¬ (code initial).Contains (continuation initial)
  returnExecutable : initial.mem.canExec (continuation initial) 4 = true

/-- A replay ends at the first arrival at the caller continuation. -/
def Completed (initial final : State) (trace : List Access) : Prop :=
  Retires (program initial.pc) trace initial final ∧ final.pc = continuation initial ∧
    ∀ observation ∈ trace, observation.1 ≠ continuation initial

def Granted (initial : State) (n : Nat) (observation : Access) : Prop :=
  (∀ i < 4, (code initial).Contains (observation.1 + BitVec.ofNat 64 i)) ∧
    initial.mem.canExec observation.1 4 = true ∧
    ∀ addr, observation.2 = some addr →
      (borrowed initial n).Contains addr ∧ initial.mem.canRead addr 1 = true

/-- Only the code, input address and readable length, stack address, and link are public.
The input contents may be secret. The complete input of at most eight bytes is declassified to
the caller. The caller controls preparation, public invocation timing, and any publication of the
returned number. Stack contents, unused registers and unrelated memory are not inputs. -/
def SamePublic (a b : State) : Prop :=
  a.pc = b.pc ∧ a.readReg64 (.gpr 0#5) = b.readReg64 (.gpr 0#5) ∧ a.sp = b.sp ∧
    continuation a = continuation b

def payload (s : State) (n : Nat) : List UInt8 :=
  inputBytes s.mem (s.readReg64 (.gpr 0#5)) n

/-- The caller keeps the code and borrowed cells stable until return. Other calls may share
the read-only loan. A peer's memory changes can occur outside the two regions. The platform
preserves the live call's registers across scheduling and does not asynchronously revoke mappings
or transfer ownership of the code and byte loan. -/
def StableLoan (initial : State) (n : Nat) (other : Memory) : Prop :=
  ∀ addr, (code initial).Contains addr ∨ (borrowed initial n).Contains addr →
    other.cells addr = initial.mem.cells addr

def PeerWrites (initial : State) (n : Nat) (writes : List Address) : Prop :=
  ∀ addr ∈ writes, ¬ (code initial).Contains addr ∧ ¬ (borrowed initial n).Contains addr

/-- Modes with only the listed integer operations and a one-byte read cannot allocate, write
memory, use the stack, invoke another function, or enter an OS action. -/
def LeafInstruction : Instr → Prop
  | .moveWide .W64 .MOVZ (.gpr _) _ _ => True
  | .cbz .W64 false (.gpr _) _ => True
  | .ldr .W32 .B8 false (.gpr _) (.PostIndex (.gpr _) _) => True
  | .logicalShift .W64 .ORR (.gpr _) (.gpr _) (.gpr _) .LSL _ => True
  | .logicalShift .W64 .ORR (.gpr _) .xzr (.gpr _) .LSL _ => True
  | .addSubImm .W64 .SUB (.gpr _) (.gpr _) _ false => True
  | .b _ => True
  | .ret (.gpr _) => True
  | _ => False

/-- A deployment may attach latency to each public instruction site and read address.
Using this model for a physical timing claim requires external evidence that the deployed
core's integer move, shift, OR and subtract, branch/return, and byte-load latencies have no
secret-operand dependence, with public scheduling and memory timing. The branch tests only
the byte count and returns to the caller's public link. Loads use public addresses, and their
values feed only the data-path OR and final moves. The pinned ISA model does not establish
this hardware assumption and no DIT feature or DIT state is assumed. -/
def traceCost (latency : Access → Nat) (trace : List Access) : Nat :=
  (trace.map latency).sum

def requirements : Discv5.Baseline.Requirements where
  image := arm64Image words
  reference :=
    ∀ initial n final trace, Entry initial n → Completed initial final trace →
      (final.readReg64 (.gpr 0#5)).toNat = reference (payload initial n) ∧
      ScratchResult initial final (payload initial n)
  abi :=
    ∀ initial n final trace, Entry initial n → Completed initial final trace →
      final.pc = continuation initial ∧ final.sp = initial.sp ∧
      final.status = .Running ∧ Preserves initial final
  memorySafety :=
    ∀ initial n final trace, Entry initial n → Completed initial final trace →
      (∀ a ∈ trace, Granted initial n a) ∧ final.mem = initial.mem
  termination :=
    ∀ initial n, Entry initial n →
      ∃ final trace, Completed initial final trace ∧
        trace.length = 5 * n + 4 ∧ trace.length ≤ 44 ∧
        StepsUntil (program initial.pc) (fun s => s.pc = continuation initial) initial final ∧
        (∀ other, StepsUntil (program initial.pc) (fun s => s.pc = continuation initial)
          initial other → other.pc = continuation initial → other = final)
  concurrency :=
    (∀ initial n final trace writes, Entry initial n → Completed initial final trace →
      PeerWrites initial n writes →
      ∀ a ∈ trace, (∀ k < 4, a.1 + BitVec.ofNat 64 k ∉ writes) ∧
        (∀ addr, a.2 = some addr → addr ∉ writes)) ∧
    (∀ initial n other final trace, Entry initial n → StableLoan initial n other →
      other.canExec (continuation initial) 4 = true → Completed initial final trace →
      ∃ otherFinal, Completed {initial with mem := other} otherFinal trace ∧
        otherFinal.readReg64 (.gpr 0#5) = final.readReg64 (.gpr 0#5) ∧ otherFinal.mem = other)
  publicTrace :=
    ∀ a b n af bf ta tb, Entry a n → Entry b n → SamePublic a b →
      Completed a af ta → Completed b bf tb → ta = tb
  disclosure :=
    ∀ a b n af bf ta tb, Entry a n → Entry b n → SamePublic a b → payload a n = payload b n →
      Completed a af ta → Completed b bf tb →
      af.readReg64 (.gpr 0#5) = bf.readReg64 (.gpr 0#5) ∧
      af.readReg64 (.gpr 1#5) = bf.readReg64 (.gpr 1#5) ∧
      af.readReg64 (.gpr 2#5) = bf.readReg64 (.gpr 2#5) ∧
      (if n = 0 then
        af.readReg64 (.gpr 3#5) = a.readReg64 (.gpr 3#5) ∧
        bf.readReg64 (.gpr 3#5) = b.readReg64 (.gpr 3#5)
       else af.readReg64 (.gpr 3#5) = bf.readReg64 (.gpr 3#5)) ∧
      af.pc = bf.pc ∧ ta = tb
  timing :=
    ∀ latency a b n af bf ta tb, Entry a n → Entry b n → SamePublic a b →
      Completed a af ta → Completed b bf tb → traceCost latency ta = traceCost latency tb
  effects :=
    (∀ i ∈ instructions, LeafInstruction i) ∧
    (∀ initial n final trace middle headTrace, Entry initial n → Completed initial final trace →
      Retires (program initial.pc) headTrace initial middle →
      middle.mem = initial.mem ∧ middle.sp = initial.sp) ∧
    (∀ initial n final trace, Entry initial n → Completed initial final trace → Preserves initial final)

abbrev EqualStatement := Discv5.Baseline.Equal requirements

end Discv5.LoadBE.ARM64
