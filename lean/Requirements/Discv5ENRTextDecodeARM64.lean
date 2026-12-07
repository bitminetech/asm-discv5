import Proofs.Discv5ENRTextDecodeARM64Memory

namespace Discv5.ENRTextDecode.ARM64

open Arm64 Discv5.Baseline

def Completed (s t : State) (ts : List Access) : Prop :=
  Retires s.pc s ts t ∧ t.pc = link s ∧ ∀ ev ∈ ts, ev.pc ≠ link s

def Granted (s : State) (ev : Access) : Prop :=
  Span (code s) ev.pc 4 ∧
    (∀ addr n, ev.read = some (addr,n) → Span (textRegion s) addr n ∨ Span (recordRegion s) addr n) ∧
    (∀ addr n value, ev.write = some (addr,n,value) → Span (recordRegion s) addr n)

def PeerWrites (s : State) (writes : List (Address × BitVec 8)) : Prop :=
  ∀ w ∈ writes, ¬(code s).Contains w.1 ∧ ¬(textRegion s).Contains w.1 ∧ ¬(recordRegion s).Contains w.1

def InOutput (s : State) (addr : Address) : Prop :=
  (recordRegion s).Contains addr

/-- The text, length, base pointers, record capacity, and continuation are public
in this ENR text conversion. The public data includes alphabet and prefix errors.
Physical timing additionally requires public translation, memory/cache, predictor,
and scheduling context with independence from unrelated secret state. -/
def SamePublic (a b : State) : Prop :=
  a.pc = b.pc ∧ a.sp = b.sp ∧ link a = link b ∧ text a = text b ∧ record a = record b ∧
    offset a = offset b ∧ count a = count b ∧ size a = size b ∧ inputBytes a = inputBytes b

def traceCost (cost : Access → Nat) (ts : List Access) : Nat := (ts.map cost).sum

def LeafInstruction : Instr → Prop
  | .logicalShift .W64 .ORR _ _ _ .LSL _ | .logicalImm .W64 .AND _ _ _ => True
  | .moveWide _ .MOVZ _ _ _ | .moveWide _ .MOVK _ _ _ => True
  | .logicalImm .W32 .ANDS .xzr (.gpr 12) _ => True
  | .b _ | .tbz .W32 _ .x3 _ _ | .bCond .HI _ | .cbz .W64 false _ _ | .bCond .CC _ | .bCond .CS _ | .bCond .EQ _ | .bCond .NE _ | .ret .lr => True
  | .ldr .W64 .X64 false _ (.Offset (.gpr 9) _) | .ldr .W64 .X64 false _ (.Offset .x1 _) |
    .ldr .W32 .W32 false _ (.PostIndex .x2 4) |
    .ldr .W32 .B8 false _ (.RegOffset .x2 (.gpr 10) .UXTX 0) |
    .ldr .W32 .B8 false _ (.RegOffset .x2 (.gpr 12) .UXTX 0) |
    .ldr .W32 .B8 false _ (.PostIndex .x2 1) => True
  | .str .X64 (.gpr 9) (.Offset .x1 _) | .str .B8 (.gpr 10) (.PostIndex .x4 1) => True
  | .addSubImm _ _ _ _ _ false | .addSubShift _ _ _ _ _ .LSL 0 => True
  | .dataProc3 .W64 .MADD _ _ _ .xzr | .dataProc2 .W64 .LSRV _ _ _ | .bitfield .W64 .UBFM _ _ 2 63 => True
  | _ => False

def requirements : Requirements where
  image := arm64Image words
  reference :=
    ∀ s t ts, Entry s → Completed s t ts →
      t.readReg64 .x0 = (result s).status ∧ t.mem = returnedMemory s
  abi :=
    ∀ s t ts, Entry s → Completed s t ts →
      t.pc = link s ∧ t.sp = s.sp ∧ t.status = .Running ∧ Preserves s t
  memorySafety :=
    ∀ s t ts, Entry s → Completed s t ts →
      (∀ ev ∈ ts, Granted s ev) ∧ (∀ a, ¬InOutput s a → t.mem.cells a = s.mem.cells a) ∧
      (∀ a, t.mem.perm a = s.mem.perm a)
  termination :=
    ∀ s, Entry s → ∃ t ts, Completed s t ts ∧ ts.length ≤ 80 + 50 * (count s).toNat ∧
      StepsUntil (program s.pc) (fun u => u.pc = link s) s t ∧
      ∀ other, StepsUntil (program s.pc) (fun u => u.pc = link s) s other → other.pc = link s → other = t
  concurrency :=
    ∀ s t ts writes, Entry s → Completed s t ts → PeerWrites s writes → ∀ ev ∈ ts,
      (∀ j < 4, ∀ w ∈ writes, ev.pc + BitVec.ofNat 64 j ≠ w.1) ∧
      (∀ addr n, ev.read = some (addr,n) → ∀ j < n, ∀ w ∈ writes, addr + BitVec.ofNat 64 j ≠ w.1) ∧
      (∀ addr n value, ev.write = some (addr,n,value) → ∀ j < n, ∀ w ∈ writes, addr + BitVec.ofNat 64 j ≠ w.1)
  publicTrace :=
    ∀ a b af bf ta tb, Entry a → Entry b → SamePublic a b →
      Completed a af ta → Completed b bf tb → ta = tb
  disclosure :=
    ∀ a b af bf ta tb, Entry a → Entry b → SamePublic a b →
      Completed a af ta → Completed b bf tb →
        ta = tb ∧ af.pc = bf.pc ∧ af.readReg64 .x0 = bf.readReg64 .x0 ∧ result a = result b
  timing :=
    ∀ cost a b af bf ta tb, Entry a → Entry b → SamePublic a b →
      Completed a af ta → Completed b bf tb → traceCost cost ta = traceCost cost tb
  effects := (∀ i ∈ instructions, LeafInstruction i) ∧ (∀ s t ts, Retires s.pc s ts t → Preserves s t)

abbrev EqualStatement := Discv5.Baseline.Equal requirements

end Discv5.ENRTextDecode.ARM64
