import Models.Discv5NodeCountX86_64

namespace Discv5.Requirements.NodeCount.X86_64

open X86 Discv5.Baseline Discv5.Model.NodeCount.X86_64 Discv5.Reference.NodeCount

def scratch (s : Cpu) : Address := s.regs.rdi
def bucket (s : Cpu) : Address := s.regs.rsi
def kind (s : Cpu) : Address := s.regs.rdx
def stack (s : Cpu) : Address := s.regs.rsp
def continuation (s : Cpu) : Address := s.mem.readSize .q (stack s)

def scratchExtent (s : Cpu) : Region := ⟨scratch s, 16⟩
def tableExtent (s : Cpu) : Region := ⟨tableBase s, slots * slotSize⟩
def stackExtent (s : Cpu) : Region := ⟨stack s, 8⟩
def codeExtent (s : Cpu) : Region := ⟨s.rip, 99⟩

structure Authority where
  read : Address → Prop
  exec : Address → Prop

def Readable (authority : Authority) (region : Region) : Prop :=
  ∀ a, region.Contains a → authority.read a ∧ canonical a = true

def Executable (authority : Authority) (region : Region) : Prop :=
  ∀ a, region.Contains a → authority.exec a ∧ canonical a = true

/-- The routing-table access is read-only. The caller supplies ordinary
little-endian RAM and holds read leases on the scratch pointer field and
routing metadata for the call. Routing table writers must serialize with
these leases. Unrelated memory may vary. The table is embedded in the live
state allocation, and a slot address of zero is reserved for absence. The
stack grant covers the eight-byte caller continuation consumed by RET. The
x86-64 environment uses ordinary RAM and 48-bit canonical addresses, with
authorization external to the pinned ISA model's total memory. -/
structure Entry (authority : Authority) (s : Cpu) : Prop where
  loaded : ImageLoaded s.rip s.mem
  codeValid : (codeExtent s).Valid
  codeExecutable : Executable authority (codeExtent s)
  live : s.ms = none
  scratchValid : (scratchExtent s).Valid
  tableValid : (tableExtent s).Valid
  stackValid : (stackExtent s).Valid
  stateOffsetValid : (s.mem.readSize .q (scratch s + 8#64)).toNat + tableOffset < 2 ^ 64
  tableNonzero : tableBase s ≠ 0#64
  scratchRead : Readable authority (scratchExtent s)
  tableRead : Readable authority (tableExtent s)
  stackRead : Readable authority (stackExtent s)
  stackAligned : (stack s).toNat % 16 = 8
  directionClear : s.flags.df = false
  returnCanonical : canonical (continuation s) = true
  returnExecutable : authority.exec (continuation s)
  returnOutside : ∀ site : Fin 31, continuation s ≠ sitePC s.rip site

abbrev ABIResult := Address × Address × Address

def returnValues (s : Cpu) : ABIResult := (s.regs.rax, s.regs.rdx, s.regs.rcx)

def referenceResult (s : Cpu) : ABIResult :=
  let table := tableBase s
  let r := count (slotAt s.mem table) (bucket s) (kind s)
  (BitVec.ofNat 64 r.count, resultAddress table r.free, resultAddress table r.oldest)

def Completed (s final : Cpu) (trace : List Observation) : Prop :=
  Replay s.rip s trace final ∧ final.rip = continuation s

/-- The routing metadata used for maintenance comprises the table pointer,
state marker, bucket and unsigned insertion timestamp for each slot. These
are admitted public inputs for this helper's architectural trace guarantee,
including the filters and relevant virtual addresses. Key material, packet
data, and all other fields may vary. Callers requiring these routing fields
to remain private need a different implementation. -/
def PublicEq (a b : Cpu) : Prop :=
  a.rip = b.rip ∧ scratch a = scratch b ∧ tableBase a = tableBase b ∧
    bucket a = bucket b ∧ kind a = kind b ∧ stack a = stack b ∧ continuation a = continuation b ∧
    ∀ i < slots, slotAt a.mem (tableBase a) i = slotAt b.mem (tableBase b) i

/-- With stable code, the comparable state of a peer execution is obtained
by keeping the pointer and routing fields fixed. This permits read-only
overlap or arbitrary changes outside that footprint. -/
def LeaseAgreement (a b : Cpu) : Prop := PublicEq a b

/-- The three return registers are the count, first free slot address and
oldest matching slot address, with zero for absence. The caller protects
any unspecified volatile register values and flags. -/
def DisclosedEq (a b : Cpu) : Prop :=
  PublicEq a b ∧ referenceResult a = referenceResult b

def Span (region : Region) (address : Address) (width : Nat) : Prop :=
  ∀ i < width, region.Contains (address + BitVec.ofNat 64 i)

def Authorized (authority : Authority) (address : Address) (width : Nat) : Prop :=
  ∀ i < width, authority.read (address + BitVec.ofNat 64 i) ∧
    canonical (address + BitVec.ofNat 64 i) = true

def ReadAllowed (authority : Authority) (s : Cpu) : DataRead → Prop
  | .input address width =>
    (width = 1 ∨ width = 8) ∧
    (Span (scratchExtent s) address width ∨ Span (tableExtent s) address width) ∧
    Authorized authority address width
  | .returnWord address =>
    address = stack s ∧ Span (stackExtent s) address 8 ∧ Authorized authority address 8

/-- This architectural timing model charges public instruction sites and
public RAM addresses and widths. Physical timing requires platform
conformance to that cost model for this instruction subset, including a
common public starting environment, public branch and address effects, and
operand-independent costs for the fixed-form loads and scalar operations.
Speculation, hardware sampling, asynchronous effects and peer-dependent
contention are outside the observation model. -/
structure PublicTiming where
  retire : Address → Nat
  read : DataRead → Nat

def timingCost (model : PublicTiming) (trace : List Observation) : Nat :=
  (trace.map fun (pc, read) =>
    model.retire pc + (read.map model.read).getD 0).sum

def admitted : Op → Bool
  | .mov .q (.reg _) (.mem _) | .mov .q (.reg _) (.reg _) | .mov .d (.reg _) (.imm _) |
    .movx .zero .d .b _ (.mem _) | .bin .xor .d (.reg _) (.reg _) |
    .bin .test .d (.reg _) (.reg _) | .bin .test .q (.reg _) (.reg _) |
    .bin .cmp .q (.reg _) (.reg _) | .bin .cmp .q (.reg _) (.mem _) |
    .bin .add .q (.reg _) (.imm _) | .un .inc .q (.reg _) | .un .dec .q (.reg _) |
    .jcc .e _ | .jcc .ne _ | .jcc .ae _ | .jmp (.rel _) | .ret => true
  | _ => false

def bound : Nat := 6 + slots * 18 + 3

def requirements : Discv5.Baseline.Requirements where
  image := Discv5.Model.NodeCount.Image.x86_64Bytes
  reference := ∀ authority s final trace, Entry authority s → Completed s final trace →
    returnValues final = referenceResult s
  abi := ∀ authority s final trace, Entry authority s → Completed s final trace →
    final.rip = continuation s ∧ Preserves s final ∧ final.regs.rsp = stack s + 8#64
  memorySafety := ∀ authority s, Entry authority s →
    (∀ reached trace, Replay s.rip s trace reached → Preserves s reached ∧ reached.ms = none) ∧
    (∀ final trace, Completed s final trace →
      (∀ read ∈ trace.filterMap Prod.snd, ReadAllowed authority s read) ∧
      (∀ event ∈ trace, ∃ site : Fin 31, event.1 = sitePC s.rip site ∧
        ∀ i < (instructionAt site).len, (codeExtent s).Contains (event.1 + BitVec.ofNat 64 i) ∧
          authority.exec (event.1 + BitVec.ofNat 64 i) ∧ canonical (event.1 + BitVec.ofNat 64 i) = true))
  termination := ∀ authority s, Entry authority s →
    (∃ final trace, Completed s final trace ∧ trace.length ≤ bound) ∧
    (∀ reached trace, Replay s.rip s trace reached → trace.length ≤ bound)
  concurrency := ∀ authorityA authorityB a b af bf x y, Entry authorityA a → Entry authorityB b →
    LeaseAgreement a b → Completed a af x → Completed b bf y →
    af.mem = a.mem ∧ bf.mem = b.mem ∧ x = y ∧ returnValues af = returnValues bf
  publicTrace := ∀ authorityA authorityB a b af bf x y, Entry authorityA a → Entry authorityB b →
    PublicEq a b → Completed a af x → Completed b bf y → x = y
  disclosure := ∀ authorityA authorityB a b af bf x y, Entry authorityA a → Entry authorityB b →
    DisclosedEq a b → Completed a af x → Completed b bf y →
    x = y ∧ af.mem = a.mem ∧ bf.mem = b.mem ∧ returnValues af = returnValues bf
  timing := (∀ site : Fin 31, admitted (instructionAt site).op = true) ∧
    ∀ model authorityA authorityB a b af bf x y, Entry authorityA a → Entry authorityB b →
      PublicEq a b → Completed a af x → Completed b bf y → timingCost model x = timingCost model y
  effects := ∀ authority s reached trace, Entry authority s → Replay s.rip s trace reached →
    Preserves s reached

abbrev Expected : Prop := Discv5.Baseline.Equal requirements

end Discv5.Requirements.NodeCount.X86_64
