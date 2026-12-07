import Models.Discv5ResultRecordARM64

namespace Discv5.Requirements.ResultRecord.ARM64

open Arm64 Discv5.Baseline Discv5.Model.ResultRecord.ARM64 Discv5.Reference.ResultRecord

def codeExtent (s : State) : Region := ⟨s.pc, 32⟩
def contextExtent (s : State) : Region := ⟨scratch s, 16⟩
def stateExtent (s : State) : Region := ⟨stateBase s, 192 + capacity⟩
def slotExtent (s : State) : Region := ⟨selected s, 448⟩

/-- A zero selector grants the stable State pointer field and local record.
A nonzero selector grants the stable borrowed Slot, with no scratch access.
The selected ENR length fits its 300-byte storage. The caller holds the
read lease while consuming the returned byte range. -/
structure Entry (s : State) : Prop where
  loaded : ImageLoaded s.pc s.mem
  codeValid : (codeExtent s).Valid
  live : s.status = .Running
  stackAligned : s.sp.toNat % 16 = 0
  returnAligned : (link s).toNat % 4 = 0
  returnExecutable : s.mem.canExec (link s) 4 = true
  returnOutside : ∀ i : Fin 8, link s ≠ sitePC s.pc i
  localValid : selected s = 0#64 → (contextExtent s).Valid ∧ (stateExtent s).Valid
  slotValid : selected s ≠ 0#64 → (slotExtent s).Valid
  localRead : selected s = 0#64 →
    s.mem.canRead (scratch s + 8#64) 8 = true ∧ s.mem.canRead (stateBase s + 184#64) 8 = true
  slotRead : selected s ≠ 0#64 → s.mem.canRead (selected s + 136#64) 8 = true
  localLength : selected s = 0#64 → (s.mem.read64 (stateBase s + 184#64)).toNat ≤ capacity
  slotLength : selected s ≠ 0#64 → (s.mem.read64 (selected s + 136#64)).toNat ≤ capacity
  localBytes : selected s = 0#64 → ∀ i < capacity,
    s.mem.canRead (stateBase s + 192#64 + BitVec.ofNat 64 i) 1 = true
  slotBytes : selected s ≠ 0#64 → ∀ i < capacity,
    s.mem.canRead (selected s + 144#64 + BitVec.ofNat 64 i) 1 = true

def returnPair (s : State) : Address × Address := (s.readReg64 (.gpr 0), s.readReg64 (.gpr 1))

def Completed (initial final : State) (trace : List Observation) : Prop :=
  Replay initial.pc initial trace final ∧ final.pc = link initial

inductive NativePrefix (initial : State) : Nat → State → State → Prop
  | done (s : State) : NativePrefix initial 0 s s
  | step {n : Nat} {s next final : State}
      (inside : s.pc ≠ link initial) (retired : Step (program initial.pc) s next)
      (tail : NativePrefix initial n next final) : NativePrefix initial (n + 1) s final

/-- The selector, relevant addresses and return site are public. The payload
and length are not inputs to control or address selection. The ABI exposes
the borrowed address and length. It does not expose other data, and the
caller protects scratch registers and flags. -/
def PublicEq (a b : State) : Prop :=
  a.pc = b.pc ∧ selected a = selected b ∧ link a = link b ∧
    (selected a = 0#64 → scratch a = scratch b ∧ stateBase a = stateBase b)

def LengthEq (a b : State) : Prop :=
  (selected a = 0#64 →
    a.mem.read64 (stateBase a + 184#64) = b.mem.read64 (stateBase b + 184#64)) ∧
  (selected a ≠ 0#64 →
    a.mem.read64 (selected a + 136#64) = b.mem.read64 (selected b + 136#64))

def LeaseAgreement (a b : State) : Prop := PublicEq a b ∧ LengthEq a b
def DisclosedEq (a b : State) : Prop := PublicEq a b ∧ outcome a = outcome b

def ReadAllowed (s : State) (read : Address × Nat) : Prop :=
  read.2 = 8 ∧ s.mem.canRead read.1 8 = true ∧
    (∀ i < 8, if selected s = 0#64 then
      (contextExtent s).Contains (read.1 + BitVec.ofNat 64 i) ∨
      (stateExtent s).Contains (read.1 + BitVec.ofNat 64 i)
    else (slotExtent s).Contains (read.1 + BitVec.ofNat 64 i))

def ResultBorrow (s : State) (returned : Address × Address) : Prop :=
  returned.2.toNat ≤ capacity ∧
    ∀ i < returned.2.toNat,
      s.mem.canRead (returned.1 + BitVec.ofNat 64 i) 1 = true ∧
      (if selected s = 0#64 then stateExtent s else slotExtent s).Contains
        (returned.1 + BitVec.ofNat 64 i)

/-- Architectural cost uses the public retired site and read address with
its width. Physical timing requires platform conformance for these integer
operations and normal RAM with the same public timing environment.
Speculation, interrupts and hardware sampling are outside this model. -/
structure PublicTiming where
  retire : Address → Nat
  read : Address → Nat → Nat

def timingCost (model : PublicTiming) (trace : List Observation) : Nat :=
  (trace.map fun (pc, read) =>
    model.retire pc + (read.map (fun (address, width) => model.read address width)).getD 0).sum

def admitted : Instr → Bool
  | .ldr .W64 .X64 false (.gpr _) (.Offset (.gpr _) _) |
    .addSubImm .W64 .ADD (.gpr _) (.gpr _) _ false |
    .cbz .W64 true (.gpr 1) _ | .ret (.gpr 30) => true
  | _ => false

def bound : Nat := 5

def requirements : Discv5.Baseline.Requirements where
  image := arm64Image Discv5.Model.ResultRecord.Image.arm64Words
  reference := ∀ s final trace, Entry s → Completed s final trace → returnPair final = outcome s
  abi := ∀ s final trace, Entry s → Completed s final trace →
    final.pc = link s ∧ Preserves s final ∧ final.sp = s.sp
  memorySafety := ∀ s, Entry s →
    (∀ n reached, NativePrefix s n s reached → Preserves s reached ∧ reached.status = .Running) ∧
    (∀ final trace, Completed s final trace →
      (∀ read ∈ trace.filterMap Prod.snd, ReadAllowed s read) ∧
      (∀ event ∈ trace, s.mem.canExec event.1 4 = true ∧
        ∀ i < 4, (codeExtent s).Contains (event.1 + BitVec.ofNat 64 i)) ∧
      ResultBorrow s (returnPair final))
  termination := ∀ s, Entry s →
    (∃ final trace, Completed s final trace ∧ NativePrefix s trace.length s final ∧ trace.length ≤ bound) ∧
    (∀ n reached, NativePrefix s n s reached → n ≤ bound)
  concurrency := ∀ a b af bf x y, Entry a → Entry b → LeaseAgreement a b →
    Completed a af x → Completed b bf y →
    af.mem = a.mem ∧ bf.mem = b.mem ∧ x = y ∧ returnPair af = returnPair bf
  publicTrace := ∀ a b af bf x y, Entry a → Entry b → PublicEq a b →
    Completed a af x → Completed b bf y → x = y
  disclosure := ∀ a b af bf x y, Entry a → Entry b → DisclosedEq a b →
    Completed a af x → Completed b bf y →
    x = y ∧ af.mem = a.mem ∧ bf.mem = b.mem ∧ returnPair af = returnPair bf
  timing := (∀ site : Fin 8, admitted instructions[site.val]! = true) ∧
    ∀ model a b af bf x y, Entry a → Entry b → PublicEq a b →
      Completed a af x → Completed b bf y → timingCost model x = timingCost model y
  effects := ∀ s n reached, Entry s → NativePrefix s n s reached →
    reached.mem = s.mem ∧ reached.oracleIdx = s.oracleIdx ∧ reached.trace = s.trace

abbrev Expected : Prop := Discv5.Baseline.Equal requirements

end Discv5.Requirements.ResultRecord.ARM64
