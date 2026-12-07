import Models.Discv5RLPBytesARM64

namespace Discv5.RLPBytes.ARM64

open Arm64 Discv5.Baseline

def Completed (s t : State) (trace : List Access) : Prop :=
  Retires s.pc s trace t ∧ t.pc = continuation s ∧ ∀ event ∈ trace, event.pc ≠ continuation s

def Granted (s : State) (event : Access) : Prop :=
  (∀ j < 4, (code s).Contains (event.pc + BitVec.ofNat 64 j)) ∧ s.mem.canExec event.pc 4 = true ∧
    (∀ addr, event.read = some addr → (input s).Contains addr ∧ s.mem.canRead addr 1 = true) ∧
    ∀ addr byte, event.write = some (addr, byte) →
      (output s).Contains addr ∧ s.mem.canWrite addr 1 = true

/-- The byte string and its length are disclosed in the canonical output, including
the literal case for one byte below 128. The source, destination, code, stack and return
addresses are public. The comparison does not expose prior output or unrelated memory. -/
def SamePublic (a b : State) : Prop :=
  a.pc = b.pc ∧ dst a = dst b ∧ src a = src b ∧ length a = length b ∧ dataBytes a = dataBytes b ∧
    a.sp = b.sp ∧ continuation a = continuation b

/-- The loader maintains the executable mapping, and the caller exclusively owns the exact
output span for the duration. The platform preserves registers and these grants across
scheduling. A peer may write elsewhere when its own permissions allow it and outside the stable input, output and code. -/
def PeerWrites (s : State) (writes : List (Address × BitVec 8)) : Prop :=
  ∀ w ∈ writes, ¬ (code s).Contains w.1 ∧ ¬ (output s).Contains w.1 ∧ ¬ (input s).Contains w.1

def applyWrites (memory : Memory) (writes : List (Address × BitVec 8)) : Memory :=
  writes.foldl (fun m change => m.write8 change.1 change.2) memory

def LeafInstruction : Instr → Prop
  | .addSubImm .W64 .SUBS .xzr .x2 1 false | .addSubImm .W64 .SUBS .xzr .x1 55 false => True
  | .addSubImm .W32 .SUBS .xzr .x3 128 false => True
  | .addSubShift .W64 _ (.gpr _) (.gpr _) (.gpr _) .LSL 0 => True
  | .addSubImm .W64 _ (.gpr _) (.gpr _) _ false => True
  | .bCond .CS _ | .bCond .HI _ | .bCond .NE _ | .b _ => True
  | .logicalShift .W64 .ORR (.gpr _) .xzr (.gpr _) .LSL 0 => True
  | .ldr .W32 .B8 false .x3 (.Offset .x1 0) | .ldr .W32 .B8 false .x3 (.PostIndex (.gpr 7) 1) => True
  | .moveWide .W64 .MOVZ (.gpr _) _ 0 | .moveWide .W32 .MOVZ (.gpr _) _ 0 => True
  | .dataProc1 .W64 .CLZ (.gpr _) (.gpr _) => True
  | .dataProc2 .W64 .LSRV (.gpr _) (.gpr _) (.gpr _) => True
  | .bitfield .W64 .UBFM (.gpr _) (.gpr _) _ _ => True
  | .str .B8 (.gpr _) (.PostIndex .x0 1) => True
  | .cbz .W64 _ (.gpr _) _ => True
  | .ret .lr => True
  | _ => False

/-- Timing is expressed with a cost per public architectural event. Instructions and stored
values are determined by the public input bytes and length. A physical result additionally
requires public scheduling, mapping, cache and predictor context, and deployment evidence
that unrelated secrets do not affect this leaf's latency. No DIT feature is assumed. -/
def traceCost (cost : Access → Nat) (trace : List Access) : Nat := (trace.map cost).sum

def requirements : Discv5.Baseline.Requirements where
  image := arm64Image words
  reference :=
    ∀ s t trace, Entry s → Completed s t trace →
      ∃ bytes, ethlibEncode (dataBytes s) = .ok bytes ∧
        t.mem = s.mem.writeBytes (output s).base bytes ∧
        t.readReg64 .x0 = (output s).base + BitVec.ofNat 64 bytes.length
  abi :=
    ∀ s t trace, Entry s → Completed s t trace →
      t.pc = continuation s ∧ t.sp = s.sp ∧ t.status = .Running ∧ Preserves s t
  memorySafety :=
    ∀ s t trace, Entry s → Completed s t trace → (∀ ev ∈ trace, Granted s ev) ∧
      ∀ addr, ¬ (output s).Contains addr → t.mem.cells addr = s.mem.cells addr
  termination :=
    ∀ s, Entry s → ∃ t trace, Completed s t trace ∧ trace.length ≤ 51 + 5 * (length s).toNat ∧
      StepsUntil (program s.pc) (fun u => u.pc = continuation s) s t ∧
      (∀ other, StepsUntil (program s.pc) (fun u => u.pc = continuation s) s other →
       other.pc = continuation s → other = t)
  concurrency :=
    (∀ s t trace writes, Entry s → Completed s t trace → PeerWrites s writes →
      ∀ ev ∈ trace,
        (∀ j < 4, ∀ w ∈ writes, ev.pc + BitVec.ofNat 64 j ≠ w.1) ∧
        (∀ addr, ev.read = some addr → ∀ w ∈ writes, addr ≠ w.1) ∧
        (∀ addr byte, ev.write = some (addr, byte) → ∀ w ∈ writes, addr ≠ w.1)) ∧
    (∀ s t trace writes, Entry s → Completed s t trace → PeerWrites s writes →
      (applyWrites s.mem writes).writeBytes (output s).base (result s) = applyWrites t.mem writes)
  publicTrace :=
    ∀ a b af bf ta tb, Entry a → Entry b → SamePublic a b →
      Completed a af ta → Completed b bf tb → ta = tb
  disclosure :=
    ∀ a b af bf ta tb, Entry a → Entry b → SamePublic a b →
      Completed a af ta → Completed b bf tb →
        ta = tb ∧ af.readReg64 .x0 = bf.readReg64 .x0 ∧ af.pc = bf.pc ∧
        af.mem.readBytes (output a).base (output a).size =
          bf.mem.readBytes (output b).base (output b).size
  timing :=
    ∀ cost a b af bf ta tb, Entry a → Entry b → SamePublic a b →
      Completed a af ta → Completed b bf tb → traceCost cost ta = traceCost cost tb
  effects :=
    (∀ i ∈ instructions, LeafInstruction i) ∧
    (∀ s t trace, Retires s.pc s trace t → Preserves s t ∧ ∀ addr, t.mem.perm addr = s.mem.perm addr)

abbrev EqualStatement := Discv5.Baseline.Equal requirements

end Discv5.RLPBytes.ARM64
