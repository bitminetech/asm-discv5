import Models.Discv5MsgFieldX86_64

namespace Discv5.Requirements.MsgField.X86_64

open X86 Discv5.Baseline Discv5.Model.MsgField.X86_64 Discv5.Reference.MsgField

def argument (s : Cpu) : Address := s.regs.rsi
def stack (s : Cpu) : Address := s.regs.rsp
def link (s : Cpu) : Address := s.mem.readSize .q (stack s)

def headerExtent (s : Cpu) : Region := ⟨header s, headerSize⟩
def recordExtent (s : Cpu) (layout : Layout) : Region :=
  ⟨tableBase s, recordSize * layout.records⟩
def stackExtent (s : Cpu) : Region := ⟨stack s, 8⟩
def codeExtent (s : Cpu) : Region := ⟨s.rip, 52⟩

structure Authority where
  read : Address → Prop
  exec : Address → Prop

def Readable (authority : Authority) (region : Region) : Prop :=
  ∀ a, region.Contains a → authority.read a ∧ canonical a = true

def Executable (authority : Authority) (region : Region) : Prop :=
  ∀ a, region.Contains a → authority.exec a ∧ canonical a = true

/-- A caller supplies a successfully decoded list in its scratch Items buffer.
The witness gives the immediate-child subtree spans of the preorder records.
It is independent of the requested index. It constrains the header, root and
each immediate-child count, while payload and descendant data may vary.
The ordinary RAM lease keeps this layout and executable bytes stable during
the call, and sibling readers may share it. The x86-64 authority supplies
canonical 48-bit ordinary RAM access and stable return-stack bytes to the
pinned model's total memory. -/
structure Entry (authority : Authority) (s : Cpu) (layout : Layout) : Prop where
  loaded : ImageLoaded s.rip s.mem
  codeValid : (codeExtent s).Valid
  codeExecutable : Executable authority (codeExtent s)
  live : s.ms = none
  stackAligned : (stack s).toNat % 16 = 8
  directionClear : s.flags.df = false
  stackValid : (stackExtent s).Valid
  stackRead : Readable authority (stackExtent s)
  returnCanonical : canonical (link s) = true
  returnExecutable : authority.exec (link s)
  returnOutside : ∀ site : Fin 16, link s ≠ sitePC s.rip site
  scratchValid : s.regs.rdi.toNat + itemsOffset + headerSize + recordSize * capacity ≤ 2 ^ 64
  headerAligned : (header s).toNat % 8 = 0
  headerValid : (headerExtent s).Valid
  recordsValid : (recordExtent s layout).Valid
  layoutValid : layout.Valid
  offsetAtLeastHeader : headerSize ≤ (relativeRecords s).toNat
  offsetAligned : (relativeRecords s).toNat % 8 = 0
  dataFits : (relativeRecords s).toNat + recordSize * layout.records ≤ (s.mem.readSize .q (header s)).toNat
  availableSize : (s.mem.readSize .q (header s)).toNat ≤ headerSize + recordSize * capacity
  recordCount : s.mem.readSize .q (header s + 16#64) = BitVec.ofNat 64 layout.records
  rootIsList : s.mem.readSize .q (tableBase s) = 2#64
  rootCount : subtreeCount s.mem (tableBase s) 0 = BitVec.ofNat 64 layout.records
  childCounts : EncodedTail (subtreeCount s.mem (tableBase s)) 1 layout.childSpans
  headerRead : Readable authority (headerExtent s)
  recordsRead : Readable authority (recordExtent s layout)

def Completed (initial final : Cpu) (trace : List Observation) : Prop :=
  Replay initial.rip initial trace final ∧ final.rip = link initial

/-- Structural layout, requested index, bases and continuation are public for
this access. The branch and read schedule reveals the number of skipped
subtrees and their record offsets. Plaintext payload values and all other
record fields remain outside the observable footprint. The caller keeps
unspecified scratch registers and flags private. -/
def PublicEq (a b : Cpu) (la lb : Layout) : Prop :=
  a.rip = b.rip ∧ header a = header b ∧ tableBase a = tableBase b ∧
    argument a = argument b ∧ link a = link b ∧ stack a = stack b ∧ la = lb

def LeaseAgreement (a b : Cpu) (la lb : Layout) : Prop := PublicEq a b la lb

def referenceResult (s : Cpu) (layout : Layout) : Address :=
  result (tableBase s) layout (argument s)

def DisclosedEq (a b : Cpu) (la lb : Layout) : Prop :=
  PublicEq a b la lb ∧ referenceResult a la = referenceResult b lb

def Span (region : Region) (address : Address) (width : Nat) : Prop :=
  ∀ i < width, region.Contains (address + BitVec.ofNat 64 i)

def Authorized (authority : Authority) (address : Address) (width : Nat) : Prop :=
  ∀ i < width, authority.read (address + BitVec.ofNat 64 i) ∧
    canonical (address + BitVec.ofNat 64 i) = true

def ReadAllowed (authority : Authority) (s : Cpu) (layout : Layout) : DataRead → Prop
  | .input address width =>
    width = 8 ∧ (Span (headerExtent s) address width ∨ Span (recordExtent s layout) address width) ∧
    Authorized authority address width
  | .returnWord address =>
    address = stack s ∧ Span (stackExtent s) address 8 ∧ Authorized authority address 8

/-- Architectural costs are a function of public retired sites, load addresses
and widths. Physical timing also requires platform conformance for these
scalar operations and ordinary RAM, with the same public initial timing
environment. Speculation, asynchronous effects and hardware data sampling
are outside this timing model. -/
structure PublicTiming where
  retire : Address → Nat
  read : DataRead → Nat

def timingCost (model : PublicTiming) (trace : List Observation) : Nat :=
  (trace.map fun (pc, read) =>
    model.retire pc + (read.map model.read).getD 0).sum

def admitted : Op → Bool
  | .lea .q _ _ | .mov .q (.reg _) (.mem _) | .mov .q (.reg _) (.reg _) |
    .mov .d (.reg _) (.imm _) | .shift .shl .q (.reg _) (.imm8 5) |
    .bin .xor .d (.reg _) (.reg _) | .bin .test .q (.reg _) (.reg _) |
    .bin .cmp .q (.reg _) (.reg _) | .bin .add .q (.reg _) (.reg _) |
    .bin .add .q (.reg _) (.mem _) | .un .dec .q (.reg _) |
    .jcc .e _ | .jcc .ae _ | .jmp (.rel _) | .ret => true
  | _ => false

def bound : Nat := 4 + capacity * 10 + 8

def requirements : Discv5.Baseline.Requirements where
  image := Discv5.Model.MsgField.Image.x86_64Bytes
  reference := ∀ authority s (children : List EthLib.Serialization.Rlp.Item) final trace, Entry authority s (Layout.ofChildren children) → Completed s final trace →
    final.regs.rax = ethlibAddress (tableBase s) (.list children) (argument s)
  abi := ∀ authority s layout final trace, Entry authority s layout → Completed s final trace →
    final.rip = link s ∧ Preserves s final ∧ final.regs.rsp = stack s + 8#64
  memorySafety := ∀ authority s layout, Entry authority s layout →
    (∀ reached trace, Replay s.rip s trace reached → Preserves s reached ∧ reached.ms = none) ∧
    (∀ final trace, Completed s final trace →
      (∀ read ∈ trace.filterMap Prod.snd, ReadAllowed authority s layout read) ∧
      (∀ event ∈ trace, ∃ site : Fin 16, event.1 = sitePC s.rip site ∧
        ∀ i < (instructionAt site).len, (codeExtent s).Contains (event.1 + BitVec.ofNat 64 i) ∧
          authority.exec (event.1 + BitVec.ofNat 64 i) ∧ canonical (event.1 + BitVec.ofNat 64 i) = true))
  termination := ∀ authority s layout, Entry authority s layout →
    (∃ final trace, Completed s final trace ∧ trace.length ≤ bound) ∧
    (∀ reached trace, Replay s.rip s trace reached → trace.length ≤ bound)
  concurrency := ∀ authorityA authorityB a b la lb af bf x y, Entry authorityA a la → Entry authorityB b lb →
    LeaseAgreement a b la lb → Completed a af x → Completed b bf y →
    af.mem = a.mem ∧ bf.mem = b.mem ∧ x = y ∧ af.regs.rax = bf.regs.rax
  publicTrace := ∀ authorityA authorityB a b la lb af bf x y, Entry authorityA a la → Entry authorityB b lb →
    PublicEq a b la lb → Completed a af x → Completed b bf y → x = y
  disclosure := ∀ authorityA authorityB a b la lb af bf x y, Entry authorityA a la → Entry authorityB b lb →
    DisclosedEq a b la lb → Completed a af x → Completed b bf y →
    x = y ∧ af.mem = a.mem ∧ bf.mem = b.mem ∧ af.regs.rax = bf.regs.rax
  timing := (∀ site : Fin 16, admitted (instructionAt site).op = true) ∧
    ∀ model authorityA authorityB a b la lb af bf x y, Entry authorityA a la → Entry authorityB b lb →
      PublicEq a b la lb → Completed a af x → Completed b bf y → timingCost model x = timingCost model y
  effects := ∀ authority s layout reached trace, Entry authority s layout → Replay s.rip s trace reached →
    Preserves s reached

abbrev Expected : Prop := Discv5.Baseline.Equal requirements

end Discv5.Requirements.MsgField.X86_64
