import Models.Discv5CloserX86_64Trace

namespace Discv5.Requirements.Closer.X86_64

open X86 Discv5.Baseline Discv5.Model.Closer.X86_64

def left (s : Cpu) : Address := s.regs.rdi
def right (s : Cpu) : Address := s.regs.rsi
def target (s : Cpu) : Address := s.regs.rdx
def stack (s : Cpu) : Address := s.regs.rsp
def continuation (s : Cpu) : Address := s.mem.readSize .q (stack s)

def leftExtent (s : Cpu) : Region := ⟨left s, 32⟩
def rightExtent (s : Cpu) : Region := ⟨right s, 32⟩
def targetExtent (s : Cpu) : Region := ⟨target s, 32⟩
def stackExtent (s : Cpu) : Region := ⟨stack s, 8⟩
def codeExtent (s : Cpu) : Region := ⟨s.rip, 51⟩

/-- The ISA model's total memory supplies values. The platform supplies stable
ordinary RAM read grants, executable mappings and a canonical SysV continuation.
The x86-64 profile uses 48-bit canonical addresses. All three 32-byte input
leases may overlap. The stack lease covers the caller's eight-byte return word. -/
structure Authority where
  read : Address → Prop
  exec : Address → Prop

def Readable (authority : Authority) (region : Region) : Prop :=
  ∀ a, region.Contains a → authority.read a ∧ canonical a = true

def Executable (authority : Authority) (region : Region) : Prop :=
  ∀ a, region.Contains a → authority.exec a ∧ canonical a = true

structure Entry (authority : Authority) (s : Cpu) : Prop where
  loaded : ImageLoaded s.rip s.mem
  codeValid : (codeExtent s).Valid
  codeExecutable : Executable authority (codeExtent s)
  live : s.ms = none
  leftValid : (leftExtent s).Valid
  rightValid : (rightExtent s).Valid
  targetValid : (targetExtent s).Valid
  stackValid : (stackExtent s).Valid
  leftRead : Readable authority (leftExtent s)
  rightRead : Readable authority (rightExtent s)
  targetRead : Readable authority (targetExtent s)
  stackRead : Readable authority (stackExtent s)
  stackAligned : (stack s).toNat % 16 = 8
  directionClear : s.flags.df = false
  returnCanonical : canonical (continuation s) = true
  returnExecutable : authority.exec (continuation s)
  returnOutside : ∀ site : Fin 18, continuation s ≠ sitePC s.rip site

def referenceResult (s : Cpu) : Address :=
  Reference.Closer.compare (Reference.Closer.pack (word s.mem (left s)) 0 4)
    (Reference.Closer.pack (word s.mem (right s)) 0 4)
    (Reference.Closer.pack (word s.mem (target s)) 0 4)

def Completed (s final : Cpu) (trace : List Observation) : Prop :=
  Replay s.rip s trace final ∧ final.rip = continuation s

/-- The node IDs of the two candidates derive from public keys. The lookup
target value can remain private, including when it identifies a public node.
All operand base addresses, code position and return information are public. -/
def PublicEq (a b : Cpu) : Prop :=
  a.rip = b.rip ∧ left a = left b ∧ right a = right b ∧ target a = target b ∧
    stack a = stack b ∧ continuation a = continuation b ∧
    ∀ i < 4, word a.mem (left a) i = word b.mem (left b) i ∧
      word a.mem (right a) i = word b.mem (right b) i

def LeaseAgreement (a b : Cpu) : Prop :=
  PublicEq a b ∧ ∀ i < 4, word a.mem (target a) i = word b.mem (target b) i

/-- The caller observes the ordering bit. The caller keeps volatile registers
and flags containing masked input values private and controls the invocation
timing, preparation and use of the result. -/
def DisclosedEq (a b : Cpu) : Prop :=
  PublicEq a b ∧ referenceResult a = referenceResult b

def WordIn (region : Region) (address : Address) : Prop :=
  ∀ i < 8, region.Contains (address + BitVec.ofNat 64 i)

def ReadAllowed (authority : Authority) (s : Cpu) : DataRead → Prop
  | .inputWord address =>
    (WordIn (leftExtent s) address ∨ WordIn (rightExtent s) address ∨ WordIn (targetExtent s) address) ∧
    ∀ i < 8, authority.read (address + BitVec.ofNat 64 i) ∧ canonical (address + BitVec.ofNat 64 i) = true
  | .returnWord address =>
    address = stack s ∧ WordIn (stackExtent s) address ∧
    ∀ i < 8, authority.read (address + BitVec.ofNat 64 i) ∧ canonical (address + BitVec.ofNat 64 i) = true

/-- Costs depend on the public retired site and read address. The target can
change intermediate values and flags used for SETB. It does not change the
taken JNE sites. Applying the model to physical time also requires platform
conformance for these integer operations and ordinary RAM accesses. Physical
observables such as speculative execution and hardware data sampling are
outside the architecture timing model. -/
structure PublicTiming where
  retire : Address → Nat
  read : DataRead → Nat

def timingCost (model : PublicTiming) (trace : List Observation) : Nat :=
  (trace.map fun (pc, read) => model.retire pc + (read.map model.read).getD 0).sum

def admitted : Op → Bool
  | .mov .q (.reg _) (.mem _) | .bin .xor .d (.reg _) (.reg _) | .bin .xor .q (.reg _) (.reg _) |
    .bswap .q _ | .bin .cmp .q (.reg _) (.reg _) | .bin .cmp .q (.reg _) (.imm _) |
    .bin .add .q (.reg _) (.imm _) | .jcc .b _ | .jcc .ne _ |
    .setcc .b (.reg _) | .movx .zero .d .b _ (.reg _) | .ret => true
  | _ => false

def requirements : Discv5.Baseline.Requirements where
  image := Discv5.Model.Closer.Image.x86_64Bytes
  reference := ∀ authority s final trace, Entry authority s → Completed s final trace →
    final.regs.rax = referenceResult s
  abi := ∀ authority s final trace, Entry authority s → Completed s final trace →
    final.rip = continuation s ∧ Preserves s final ∧ final.regs.rsp = stack s + 8#64
  memorySafety := ∀ authority s, Entry authority s →
    (∀ reached trace, Replay s.rip s trace reached → Preserves s reached ∧ reached.ms = none) ∧
    (∀ final trace, Completed s final trace →
      (∀ read ∈ trace.filterMap Prod.snd, ReadAllowed authority s read) ∧
      (∀ event ∈ trace, ∃ site : Fin 18, event.1 = sitePC s.rip site ∧
        ∀ i < (instructionAt site).len, (codeExtent s).Contains (event.1 + BitVec.ofNat 64 i) ∧
          authority.exec (event.1 + BitVec.ofNat 64 i) ∧ canonical (event.1 + BitVec.ofNat 64 i) = true))
  termination := ∀ authority s, Entry authority s →
    (∃ final trace, Completed s final trace ∧ trace.length ≤ 51) ∧
    (∀ reached trace, Replay s.rip s trace reached → trace.length ≤ 51)
  concurrency := ∀ authorityA authorityB a b af bf x y, Entry authorityA a → Entry authorityB b →
    LeaseAgreement a b → Completed a af x → Completed b bf y →
    af.mem = a.mem ∧ bf.mem = b.mem ∧ af.regs.rax = bf.regs.rax
  publicTrace := ∀ authorityA authorityB a b af bf x y, Entry authorityA a → Entry authorityB b →
    PublicEq a b → Completed a af x → Completed b bf y → x = y
  disclosure := ∀ authorityA authorityB a b af bf x y, Entry authorityA a → Entry authorityB b →
    DisclosedEq a b → Completed a af x → Completed b bf y →
    x = y ∧ af.mem = a.mem ∧ bf.mem = b.mem ∧ af.regs.rax = bf.regs.rax
  timing := (∀ site : Fin 18, admitted (instructionAt site).op = true) ∧
    ∀ model authorityA authorityB a b af bf x y, Entry authorityA a → Entry authorityB b →
      PublicEq a b → Completed a af x → Completed b bf y → timingCost model x = timingCost model y
  effects := ∀ authority s reached trace, Entry authority s → Replay s.rip s trace reached →
    Preserves s reached

abbrev Expected : Prop := Discv5.Baseline.Equal requirements

end Discv5.Requirements.Closer.X86_64
