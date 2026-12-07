import Models.Discv5LogDistanceX86_64

namespace Discv5.LogDistance.X86_64

open X86 Discv5.Baseline

/-- The x86 instruction semantics uses total memory. The loader and caller establish
the actual readable and executable mappings for the lifetime of the invocation. -/
structure Authority where
  readable : Address → Prop
  executable : Address → Prop

structure Entry (authority : Authority) (s : Cpu) : Prop where
  live : s.ms = none
  loaded : ImageLoaded s.rip s.mem
  codeExtent : (code s).Valid
  leftExtent : (leftBuffer s).Valid
  rightExtent : (rightBuffer s).Valid
  stackExtent : (stackSlot s).Valid
  stackAlignment : s.regs.rsp.toNat % 16 = 8
  directionClear : s.flags.df = false
  returnStackCanonical : canonical (s.regs.rsp + 8#64) = true
  loopTarget : canonical (s.rip + 7#64) = true
  hitTarget : canonical (s.rip + 40#64) = true
  returnTarget : canonical (continuation s) = true
  executable : ∀ addr, (code s).Contains addr → authority.executable addr
  leftReadable : ∀ addr, (leftBuffer s).Contains addr → authority.readable addr
  rightReadable : ∀ addr, (rightBuffer s).Contains addr → authority.readable addr
  stackReadable : ∀ addr, (stackSlot s).Contains addr → authority.readable addr
  returnOutside : ¬ (code s).Contains (continuation s)
  returnExecutable : authority.executable (continuation s)

/-- Fetched execution ends at the first arrival at the caller continuation. -/
def Completed (s t : Cpu) (trace : List Access) : Prop :=
  Retires s.rip s trace t ∧ t.rip = continuation s ∧ ∀ event ∈ trace, event.1 ≠ continuation s

def instructionSites : List (Nat × Instr) := offsets.zip instructions

def FetchGrant (authority : Authority) (s : Cpu) (ip : Address) : Prop :=
  ∃ site ∈ instructionSites,
    ip = s.rip + BitVec.ofNat 64 site.1 ∧
      ∀ j < site.2.len, (code s).Contains (ip + BitVec.ofNat 64 j) ∧
        authority.executable (ip + BitVec.ofNat 64 j)

def Protected (s : Cpu) (addr : Address) : Prop :=
  (code s).Contains addr ∨ (leftBuffer s).Contains addr ∨ (rightBuffer s).Contains addr ∨
    (stackSlot s).Contains addr

def DataGrant (authority : Authority) (s : Cpu) (addr : Address) (width : Nat) : Prop :=
  width = 8 ∧
    ∃ region, (region = leftBuffer s ∨ region = rightBuffer s ∨ region = stackSlot s) ∧
      ∀ j < width, region.Contains (addr + BitVec.ofNat 64 j) ∧
        authority.readable (addr + BitVec.ofNat 64 j)

def Granted (authority : Authority) (s : Cpu) (event : Access) : Prop :=
  FetchGrant authority s event.1 ∧
    ∀ addr width, event.2 = some (addr, width) → DataGrant authority s addr width

/-- IDs are public Keccak-256 digests of discovery public keys (wire.md and enr.md).
The caller is responsible for this classification. Both complete IDs, input addresses, stack
slot and return target, and the exact loaded symbol are public. Undefined arithmetic flags
use the pinned model oracle and are ABI-clobbered. The direction flag is preserved. -/
def SamePublic (a b : Cpu) : Prop :=
  a.rip = b.rip ∧ a.regs.rdi = b.regs.rdi ∧ a.regs.rsi = b.regs.rsi ∧
    a.regs.rsp = b.regs.rsp ∧ continuation a = continuation b ∧
    ∀ i < 4, idWord a.mem a.regs.rdi i = idWord b.mem b.regs.rdi i ∧
      idWord a.mem a.regs.rsi i = idWord b.mem b.regs.rsi i

/-- Stable read-only code, public ID loans, and the caller's return slot admit concurrent
readers. The scheduler preserves registers and mapping grants for the active invocation. -/
def StableLoan (s : Cpu) (other : Mem) : Prop :=
  ∀ addr, Protected s addr → other.read addr = s.mem.read addr

def PeerWrites (s : Cpu) (writes : List Address) : Prop :=
  ∀ addr ∈ writes, ¬ Protected s addr

def LeafInstruction (i : Instr) : Prop :=
  match i.op with
  | .mov .d (.reg .rax _) (.imm _) => True
  | .mov .q (.reg .rdx _) (.mem operand) => operand = { base := some .rdi, index := some .rcx }
  | .bin .xor .q (.reg .rdx _) (.mem operand) => operand = { base := some .rsi, index := some .rcx }
  | .bswap .q .rdx => True
  | .bin .xor .d (.reg .rcx _) (.reg .rcx _) => True
  | .bin .xor .d (.reg .rax _) (.reg .rax _) => True
  | .bin .test .q (.reg .rdx _) (.reg .rdx _) => True
  | .bin .sub .q (.reg .rax _) (.imm _) => True
  | .bin .add .q (.reg .rcx _) (.imm _) => True
  | .bin .cmp .q (.reg .rcx _) (.imm _) => True
  | .bin .add .q (.reg .rax _) (.reg .rdx _) => True
  | .bitcnt .bsr .q .rdx (.reg .rdx _) => True
  | .jcc .ne _ | .jcc .b _ | .ret => True
  | _ => False

/-- The public architectural trace model prices instruction and read sites. A physical
timing claim additionally needs deployment evidence that scheduling, memory and prediction
state are public and that the execution has no latency dependence on unrelated secrets.
The BSR source, the branch tests and the popped return word are public. -/
def traceCost (latency : Access → Nat) (trace : List Access) : Nat :=
  (trace.map latency).sum

def requirements : Discv5.Baseline.Requirements where
  image := byteImage
  reference :=
    ∀ authority s t trace, Entry authority s → Completed s t trace →
      t.regs.rax = BitVec.ofNat 64 (reference (readNodeId s.mem s.regs.rdi) (readNodeId s.mem s.regs.rsi))
  abi :=
    ∀ authority s t trace, Entry authority s → Completed s t trace →
      t.rip = continuation s ∧ t.regs.rsp = s.regs.rsp + 8 ∧ t.ms = none ∧
        protectedState s = protectedState t
  memorySafety :=
    ∀ authority s t trace, Entry authority s → Completed s t trace →
      (∀ event ∈ trace, Granted authority s event) ∧ t.mem = s.mem
  termination :=
    ∀ authority s, Entry authority s →
      ∃ t trace, Completed s t trace ∧ trace.length ≤ 40 ∧
        ∀ other otherTrace, Completed s other otherTrace → other = t ∧ otherTrace = trace
  concurrency :=
    (∀ authority s t trace writes, Entry authority s → Completed s t trace → PeerWrites s writes →
      ∀ event ∈ trace, (∀ site ∈ instructionSites, event.1 = s.rip + BitVec.ofNat 64 site.1 →
          ∀ j < site.2.len, event.1 + BitVec.ofNat 64 j ∉ writes) ∧
        (∀ addr width, event.2 = some (addr, width) → ∀ j < width, addr + BitVec.ofNat 64 j ∉ writes)) ∧
    (∀ authority s other t trace, Entry authority s → StableLoan s other → Completed s t trace →
      ∃ otherFinal, Completed {s with mem := other} otherFinal trace ∧
        otherFinal.regs.rax = t.regs.rax ∧ otherFinal.mem = other)
  publicTrace :=
    ∀ leftAuth rightAuth a b af bf ta tb, Entry leftAuth a → Entry rightAuth b → SamePublic a b →
      Completed a af ta → Completed b bf tb → ta = tb
  disclosure :=
    ∀ leftAuth rightAuth a b af bf ta tb, Entry leftAuth a → Entry rightAuth b → SamePublic a b →
      Completed a af ta → Completed b bf tb →
      af.regs.rax = bf.regs.rax ∧ af.rip = bf.rip ∧ af.regs.rsp = bf.regs.rsp ∧ ta = tb
  timing :=
    ∀ latency leftAuth rightAuth a b af bf ta tb,
      Entry leftAuth a → Entry rightAuth b → SamePublic a b →
      Completed a af ta → Completed b bf tb → traceCost latency ta = traceCost latency tb
  effects :=
    (∀ i ∈ instructions, LeafInstruction i) ∧
    (∀ s middle trace, Retires s.rip s trace middle → middle.mem = s.mem) ∧
    (∀ s t trace, Completed s t trace → protectedState s = protectedState t)

abbrev EqualStatement := Discv5.Baseline.Equal requirements

end Discv5.LogDistance.X86_64
