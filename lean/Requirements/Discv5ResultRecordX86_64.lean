import Models.Discv5ResultRecordX86_64

namespace Discv5.Requirements.ResultRecord.X86_64

open X86 Discv5.Baseline Discv5.Model.ResultRecord.X86_64 Discv5.Reference.ResultRecord

def codeExtent (s : Cpu) : Region := ⟨s.rip, 39⟩
def contextExtent (s : Cpu) : Region := ⟨scratch s, 16⟩
def stateExtent (s : Cpu) : Region := ⟨stateBase s, 192 + capacity⟩
def slotExtent (s : Cpu) : Region := ⟨selected s, 448⟩

def stackExtent (s : Cpu) : Region := ⟨stack s, 8⟩

structure Authority where
  read : Address → Prop
  exec : Address → Prop

def Readable (authority : Authority) (region : Region) : Prop :=
  ∀ a, region.Contains a → authority.read a ∧ canonical a = true

def Executable (authority : Authority) (region : Region) : Prop :=
  ∀ a, region.Contains a → authority.exec a ∧ canonical a = true

/-- A zero selector grants the stable State pointer field and local record.
A nonzero selector grants the stable borrowed Slot, with no scratch access.
The selected ENR length fits its 300-byte storage. The caller holds the
read lease while consuming the returned byte range. The x86-64 profile also
provides a readable eight-byte return slot and 48-bit canonical addresses. -/
structure Entry (authority : Authority) (s : Cpu) : Prop where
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
  returnOutside : ∀ i : Fin 9, link s ≠ sitePC s.rip i
  localValid : selected s = 0#64 → (contextExtent s).Valid ∧ (stateExtent s).Valid
  slotValid : selected s ≠ 0#64 → (slotExtent s).Valid
  localRead : selected s = 0#64 → Readable authority (contextExtent s) ∧ Readable authority (stateExtent s)
  slotRead : selected s ≠ 0#64 → Readable authority (slotExtent s)
  localLength : selected s = 0#64 → (s.mem.readSize .q (stateBase s + 184#64)).toNat ≤ capacity
  slotLength : selected s ≠ 0#64 → (s.mem.readSize .q (selected s + 136#64)).toNat ≤ capacity
def returnPair (s : Cpu) : Address × Address := (s.regs.rax, s.regs.rdx)

def Completed (initial final : Cpu) (trace : List Observation) : Prop :=
  Replay initial.rip initial trace final ∧ final.rip = link initial

/-- The selector, relevant addresses and return site are public. The payload
and length are not inputs to control or address selection. The ABI exposes
the borrowed address and length. It does not expose other data, and the
caller protects scratch registers and flags. -/
def PublicEq (a b : Cpu) : Prop :=
  a.rip = b.rip ∧ selected a = selected b ∧ link a = link b ∧ stack a = stack b ∧
    (selected a = 0#64 → scratch a = scratch b ∧ stateBase a = stateBase b)

def LengthEq (a b : Cpu) : Prop :=
  (selected a = 0#64 →
    a.mem.readSize .q (stateBase a + 184#64) = b.mem.readSize .q (stateBase b + 184#64)) ∧
  (selected a ≠ 0#64 →
    a.mem.readSize .q (selected a + 136#64) = b.mem.readSize .q (selected b + 136#64))

def LeaseAgreement (a b : Cpu) : Prop := PublicEq a b ∧ LengthEq a b
def DisclosedEq (a b : Cpu) : Prop := PublicEq a b ∧ outcome a = outcome b

def Span (region : Region) (address : Address) (width : Nat) : Prop :=
  ∀ i < width, region.Contains (address + BitVec.ofNat 64 i)

def Authorized (authority : Authority) (address : Address) (width : Nat) : Prop :=
  ∀ i < width, authority.read (address + BitVec.ofNat 64 i) ∧
    canonical (address + BitVec.ofNat 64 i) = true

def ReadAllowed (authority : Authority) (s : Cpu) : DataRead → Prop
  | .input address width =>
    width = 8 ∧ Authorized authority address width ∧
      (if selected s = 0#64 then
        Span (contextExtent s) address width ∨ Span (stateExtent s) address width
      else Span (slotExtent s) address width)
  | .returnWord address =>
    address = stack s ∧ Span (stackExtent s) address 8 ∧ Authorized authority address 8

def ResultBorrow (authority : Authority) (s : Cpu) (returned : Address × Address) : Prop :=
  returned.2.toNat ≤ capacity ∧ Authorized authority returned.1 returned.2.toNat ∧
    Span (if selected s = 0#64 then stateExtent s else slotExtent s) returned.1 returned.2.toNat

/-- Architectural cost uses the public retired site and read address with
its width. Physical timing requires platform conformance for these integer
operations and normal RAM with the same public timing environment.
Speculation, interrupts and hardware sampling are outside this model. -/
structure PublicTiming where
  retire : Address → Nat
  read : DataRead → Nat

def timingCost (model : PublicTiming) (trace : List Observation) : Nat :=
  (trace.map fun (pc, read) =>
    model.retire pc + (read.map model.read).getD 0).sum

def admitted : Op → Bool
  | .mov .q (.reg _) (.mem _) | .lea .q _ _ | .bin .test .q (.reg _) (.reg _) |
    .jcc .ne _ | .ret => true
  | _ => false

def bound : Nat := 6

def requirements : Discv5.Baseline.Requirements where
  image := Discv5.Model.ResultRecord.Image.x86_64Bytes
  reference := ∀ authority s final trace, Entry authority s → Completed s final trace →
    returnPair final = outcome s
  abi := ∀ authority s final trace, Entry authority s → Completed s final trace →
    final.rip = link s ∧ Preserves s final ∧ final.regs.rsp = stack s + 8#64
  memorySafety := ∀ authority s, Entry authority s →
    (∀ reached trace, Replay s.rip s trace reached → Preserves s reached ∧ reached.ms = none) ∧
    (∀ final trace, Completed s final trace →
      (∀ read ∈ trace.filterMap Prod.snd, ReadAllowed authority s read) ∧
      (∀ event ∈ trace, ∃ site : Fin 9, event.1 = sitePC s.rip site ∧
        ∀ i < (instructionAt site).len, (codeExtent s).Contains (event.1 + BitVec.ofNat 64 i) ∧
          authority.exec (event.1 + BitVec.ofNat 64 i) ∧ canonical (event.1 + BitVec.ofNat 64 i) = true) ∧
      ResultBorrow authority s (returnPair final))
  termination := ∀ authority s, Entry authority s →
    (∃ final trace, Completed s final trace ∧ trace.length ≤ bound) ∧
    (∀ reached trace, Replay s.rip s trace reached → trace.length ≤ bound)
  concurrency := ∀ authorityA authorityB a b af bf x y, Entry authorityA a → Entry authorityB b →
    LeaseAgreement a b → Completed a af x → Completed b bf y →
    af.mem = a.mem ∧ bf.mem = b.mem ∧ x = y ∧ returnPair af = returnPair bf
  publicTrace := ∀ authorityA authorityB a b af bf x y, Entry authorityA a → Entry authorityB b →
    PublicEq a b → Completed a af x → Completed b bf y → x = y
  disclosure := ∀ authorityA authorityB a b af bf x y, Entry authorityA a → Entry authorityB b →
    DisclosedEq a b → Completed a af x → Completed b bf y →
    x = y ∧ af.mem = a.mem ∧ bf.mem = b.mem ∧ returnPair af = returnPair bf
  timing := (∀ site : Fin 9, admitted (instructionAt site).op = true) ∧
    ∀ model authorityA authorityB a b af bf x y, Entry authorityA a → Entry authorityB b →
      PublicEq a b → Completed a af x → Completed b bf y → timingCost model x = timingCost model y
  effects := ∀ authority s reached trace, Entry authority s → Replay s.rip s trace reached →
    Preserves s reached

abbrev Expected : Prop := Discv5.Baseline.Equal requirements

end Discv5.Requirements.ResultRecord.X86_64
