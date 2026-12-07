import Models.Discv5ResultRecordRISCV64Replay
import Reference.Discv5ResultRecord

noncomputable section

namespace Discv5.Requirements.ResultRecord.RISCV64

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM Discv5.Model.ResultRecord.RISCV64
open Discv5.Reference.ResultRecord
open Discv5.LoadBE.RISCV64 (Machine Site Encoding)

def codeExtent (s : Machine) : Region := ⟨pc s, executableExtent⟩
def contextExtent (s : Machine) : Region := ⟨scratch s, if selected s = 0#64 then 16 else 0⟩
def stateExtent (mapping : LinuxMapping) (s : Machine) : Region := ⟨stateBase mapping s, 192 + capacity⟩
def slotExtent (s : Machine) : Region := ⟨selected s, 448⟩
def recordExtent (mapping : LinuxMapping) (s : Machine) : Region :=
  if selected s = 0#64 then stateExtent mapping s else slotExtent s

/-- The Linux U-mode boundary supplies stable ordinary RAM for the local
context and State when the selector is zero, or the selected Slot otherwise.
With a nonzero selector the context loan is empty. The selected length fits
its 300-byte storage. The ordinary metadata loads are naturally aligned.
The caller keeps the returned ENR range leased while consuming it. -/
structure Entry (mapping : LinuxMapping) (s : Machine) : Prop where
  environment : ReplayEnvironment mapping s (pc s) (contextExtent s) (recordExtent mapping s)
  atPC : s.regs.get? .PC = some (pc s)
  scratchRegister : s.regs.get? .x10 = some (scratch s)
  selectorRegister : s.regs.get? .x11 = some (selected s)
  returnRegister : s.regs.get? .x1 = some (link s)
  stackAlign : ∃ stack : Address, s.regs.get? .x2 = some stack ∧ stack.toNat % 16 = 0
  returnAligned : Sail.BitVec.access (link s) 0 = 0#1
  returnExecutable : mapping.executable (link s)
  returnOutside : ∀ site ∈ sites, link s ≠ pc s + BitVec.ofNat 64 site.offset
  contextValid : selected s = 0#64 → (contextExtent s).Valid
  recordValid : (recordExtent mapping s).Valid
  contextAligned : selected s = 0#64 → (scratch s).toNat % 8 = 0
  stateAligned : selected s = 0#64 → (stateBase mapping s).toNat % 8 = 0
  slotAligned : selected s ≠ 0#64 → (selected s).toNat % 8 = 0
  localLength : selected s = 0#64 → (mappedBytes mapping (stateBase mapping s + 184#64) 8).toNat ≤ capacity
  slotLength : selected s ≠ 0#64 → (mappedBytes mapping (selected s + 136#64) 8).toNat ≤ capacity

def returnPair (s : Machine) : Option Address × Option Address := (s.regs.get? .x10, s.regs.get? .x11)
def expectedPair (mapping : LinuxMapping) (s : Machine) : Option Address × Option Address :=
  (some (outcome mapping s).1, some (outcome mapping s).2)

def Completed (initial final : Machine) (trace : List Observation) : Prop :=
  Replay (pc initial) initial trace final ∧ final.regs.get? .PC = some (link initial)

/-- The selector, relevant addresses and return site are public. The payload
and length are not inputs to control or address selection. The ABI exposes
the borrowed address and length. It does not expose other data, and the
caller protects scratch registers and flags. -/
def PublicEq (mapA mapB : LinuxMapping) (a b : Machine) : Prop :=
  pc a = pc b ∧ selected a = selected b ∧ link a = link b ∧
    (selected a = 0#64 → scratch a = scratch b ∧ stateBase mapA a = stateBase mapB b)

def LengthEq (mapA mapB : LinuxMapping) (a b : Machine) : Prop :=
  (selected a = 0#64 →
    mappedBytes mapA (stateBase mapA a + 184#64) 8 = mappedBytes mapB (stateBase mapB b + 184#64) 8) ∧
  (selected a ≠ 0#64 →
    mappedBytes mapA (selected a + 136#64) 8 = mappedBytes mapB (selected b + 136#64) 8)

def LeaseAgreement (mapA mapB : LinuxMapping) (a b : Machine) : Prop := PublicEq mapA mapB a b ∧ LengthEq mapA mapB a b
def DisclosedEq (mapA mapB : LinuxMapping) (a b : Machine) : Prop := PublicEq mapA mapB a b ∧ outcome mapA a = outcome mapB b

def ReadAllowed (mapping : LinuxMapping) (s : Machine) (read : Address × Nat) : Prop :=
  read.2 = 8 ∧ authorizes (contextExtent s) (recordExtent mapping s) read.1 read.2 ∧
    ∀ i < read.2, mapping.readable (read.1 + BitVec.ofNat 64 i)

def ResultBorrow (mapping : LinuxMapping) (s : Machine) : Prop :=
  let result := outcome mapping s
  result.2.toNat ≤ capacity ∧
    Span (recordExtent mapping s) result.1 result.2.toNat ∧
    ∀ i < result.2.toNat, mapping.readable (result.1 + BitVec.ofNat 64 i)

def admitted : instruction → Bool
  | .ITYPE (_, _, _, .ADDI) | .BTYPE (_, _, _, .BNE) |
    .LOAD (_, _, _, false, 8) | .JALR (_, .Regidx 1, .Regidx 0) => true
  | _ => false

/-- Architectural timing charges the public retired site, width and ordinary
RAM fetch and data addresses. Platform conformance for those fixed-form scalar
operations and ordinary RAM is required for physical timing. Scheduling
interference, speculation, hardware sampling and asynchronous effects are
outside this model. -/
structure PublicTiming where
  retire : Address → Nat
  fetch : Address → Nat → Nat
  read : Address → Nat → Nat

def timingCost (model : PublicTiming) (trace : List Observation) : Nat :=
  (trace.map fun event =>
    model.retire event.pc +
      (event.fetches.map (fun (a, n) => model.fetch a n)).sum +
      (event.data.map (fun (a, n) => model.read a n)).getD 0).sum

def bound : Nat := 5

def requirements : Discv5.Baseline.Requirements where
  image := Discv5.Model.ResultRecord.Image.riscv64Bytes
  reference := ∀ mapping s final trace, Entry mapping s → Completed s final trace →
    returnPair final = expectedPair mapping s
  abi := ∀ mapping s final trace, Entry mapping s → Completed s final trace →
    final.regs.get? .PC = some (link s) ∧ Preserves s final
  memorySafety := ∀ mapping s, Entry mapping s →
    (∀ reached trace, Replay (pc s) s trace reached → Preserves s reached) ∧
    (∀ final trace, Completed s final trace →
      (∀ read ∈ trace.filterMap Observation.data, ReadAllowed mapping s read) ∧
      (∀ observation ∈ trace, ∀ (fetch : Address × Nat), fetch ∈ observation.fetches →
        Span (codeExtent s) fetch.1 fetch.2 ∧ ∀ i < fetch.2,
          mapping.executable (fetch.1 + BitVec.ofNat 64 i)) ∧ ResultBorrow mapping s)
  termination := ∀ mapping s, Entry mapping s →
    (∃ final trace, Completed s final trace ∧ trace.length ≤ bound) ∧
    (∀ reached trace, Replay (pc s) s trace reached → trace.length ≤ bound)
  concurrency := ∀ mapA mapB a b af bf x y, Entry mapA a → Entry mapB b →
    LeaseAgreement mapA mapB a b → Completed a af x → Completed b bf y →
    af.mem = a.mem ∧ bf.mem = b.mem ∧ x = y ∧ returnPair af = returnPair bf
  publicTrace := ∀ mapA mapB a b af bf x y, Entry mapA a → Entry mapB b →
    PublicEq mapA mapB a b → Completed a af x → Completed b bf y → x = y
  disclosure := ∀ mapA mapB a b af bf x y, Entry mapA a → Entry mapB b →
    DisclosedEq mapA mapB a b → Completed a af x → Completed b bf y →
    x = y ∧ af.mem = a.mem ∧ bf.mem = b.mem ∧ returnPair af = returnPair bf
  timing := (∀ site : Fin 8, admitted (siteAt site).scalar = true) ∧
    ∀ model mapA mapB a b af bf x y, Entry mapA a → Entry mapB b →
      PublicEq mapA mapB a b → Completed a af x → Completed b bf y →
      timingCost model x = timingCost model y
  effects := ∀ mapping s reached trace, Entry mapping s → Replay (pc s) s trace reached →
    reached.mem = s.mem ∧ reached.tags = s.tags ∧ reached.sailOutput = s.sailOutput

abbrev Expected : Prop := Discv5.Baseline.Equal requirements

end Discv5.Requirements.ResultRecord.RISCV64
