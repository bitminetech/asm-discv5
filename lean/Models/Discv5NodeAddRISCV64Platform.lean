import Models.Discv5NodeAddRISCV64Replay

noncomputable section

namespace Discv5.NodeAdd.RISCV64

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM
open Discv5.LogDistance.RISCV64 (Machine)
open Discv5.Bucket.RISCV64 (Placement view savedGpr)

def volatile : Register → Bool
  | .PC | .nextPC | .x1 | .x2 | .x5 | .x6 | .x7 | .x8 | .x9 |
    .x10 | .x11 | .x12 | .x13 | .x14 | .x15 | .x16 | .x17 |
    .x18 | .x19 | .x20 | .x21 | .x22 | .x23 | .x24 | .x25 | .x26 | .x27 |
    .x28 | .x29 | .x30 | .x31 => true
  | _ => false

structure Kept (s t : Machine) : Prop where
  registers : ∀ r, volatile r = false → t.regs.get? r = s.regs.get? r
  tags : t.tags = s.tags
  effects : t.sailOutput = s.sailOutput
  cycles : t.cycleCount = s.cycleCount
  choices : t.choiceState = s.choiceState

theorem Kept.refl (s : Machine) : Kept s s := ⟨fun _ _ => rfl, rfl, rfl, rfl, rfl⟩

theorem Kept.trans {s t u : Machine} (a : Kept s t) (b : Kept t u) : Kept s u :=
  ⟨fun r kept => (b.registers r kept).trans (a.registers r kept), b.tags.trans a.tags,
    b.effects.trans a.effects, b.cycles.trans a.cycles, b.choices.trans a.choices⟩

def Stable (p : Placement) (s t : Machine) : Prop := Kept s t ∧ RAMFrame p.ordinary s t

def Readable (p : Placement) (s : Machine) : Address → Prop := InRegions (readRegions p s)
def Writable (p : Placement) (s : Machine) : Address → Prop := InRegions (writeRegions p s)
def Text (base : Address) : Address → Prop := InRegions (codeRegions base)

def SpanOf (permitted : Address → Prop) (address : Address) (width : Nat) : Prop :=
  ∀ i < width, permitted (address + BitVec.ofNat 64 i)

def OwnsPhysical (p : Placement) (s : Machine) (physical : Address) : Prop :=
  ∃ address, Writable p s address ∧ p.physical address = physical

def Frame (p : Placement) (s t : Machine) : Prop :=
  Stable p s t ∧ ∀ physical, ¬OwnsPhysical p s physical → t.mem[physical.toNat]? = s.mem[physical.toNat]?

/-- The caller and loader supply ordinary mapped RAM and the U-mode
translation services used by the native scalar and compressed instructions. -/
structure Boundary (p : Placement) (initial : Machine) (base : Address) : Prop where
  /-- Sail's `initialize_registers` installs these caller-saved RV64 registers.
  Their values are arbitrary and can differ between executions. -/
  argumentTemporaries : ∃ a3 a4, initial.regs.get? .x13 = some a3 ∧ initial.regs.get? .x14 = some a4
  user : initial.regs.get? .cur_privilege = some .User
  profile : ∀ t, Kept initial t →
    (currentlyEnabled .Ext_Zca).run t = .ok true t ∧
    (currentlyEnabled .Ext_Zicfilp).run t = .ok false t
  fetchRAM : ∀ t, Stable p initial t → ∀ address width, (width = 2 ∨ width = 4) →
    SpanOf (Text base) address width →
    ReadAt (view p t) t address (p.physical address) width (.InstructionFetch ())
  readRAM : ∀ t, Stable p initial t → ∀ address width, (width = 1 ∨ width = 4 ∨ width = 8) →
    SpanOf (Readable p initial) address width → address.toNat % width = 0 →
    ReadAt (view p t) t address (p.physical address) width (.Load .Data)
  writeRAM : ∀ t, Stable p initial t → ∀ address width, (width = 1 ∨ width = 4 ∨ width = 8) →
    SpanOf (Writable p initial) address width → address.toNat % width = 0 →
    Discv5.ENREndpoint.RISCV64.OrdinaryWrite t address (p.physical address) width
  addressUnmasked : ∀ t, Stable p initial t → ∀ address, Readable p initial address →
    (transform_effective_address (.Virtaddr address) (.Load .Data)).run t = .ok (.Virtaddr address) t
  dataProfile : ∀ t, Stable p initial t → ∃ status mode,
    t.regs.get? .mstatus = some status ∧ _get_Mstatus_MPRV status = 0#1 ∧
    (translationMode .User).run t = .ok mode t
  execGrant : ∀ address, Text base address → p.executable address ∧ p.ordinary (p.physical address)
  readGrant : ∀ address, Readable p initial address → p.readable address ∧ p.ordinary (p.physical address)
  writeGrant : ∀ address, Writable p initial address → p.writable address ∧ p.ordinary (p.physical address)
  fetchContiguous : ∀ address width, (width = 2 ∨ width = 4) → SpanOf (Text base) address width →
    ∀ i < width, p.physical (address + BitVec.ofNat 64 i) = p.physical address + BitVec.ofNat 64 i
  readContiguous : ∀ address width, (width = 4 ∨ width = 8) → SpanOf (Readable p initial) address width →
    address.toNat % width = 0 →
    ∀ i < width, p.physical (address + BitVec.ofNat 64 i) = p.physical address + BitVec.ofNat 64 i
  writeContiguous : ∀ address width, (width = 4 ∨ width = 8) → SpanOf (Writable p initial) address width →
    address.toNat % width = 0 →
    ∀ i < width, p.physical (address + BitVec.ofNat 64 i) = p.physical address + BitVec.ofNat 64 i
  backingSeparate : ∀ a b, a ≠ b → Writable p initial a → (Readable p initial b ∨ Writable p initial b) →
    p.physical a ≠ p.physical b
  codeSeparate : ∀ a b, Writable p initial a → Text base b → p.physical a ≠ p.physical b

structure Entry (p : Placement) (s : Machine) (base : Address) (enr : EthLib.Networking.Enr.Enr) : Prop where
  pc : s.regs.get? .PC = some base
  callerLoaded : Loaded p s base linkedBytes
  childLoaded : ∀ child, Loaded p s (childPC base child) (childBytes child)
  logLoaded : Discv5.LogDistance.RISCV64.LoadedImage (view p s) (logCode base).base
  lanLoaded : Loaded p s (lanCode base).base Discv5.IPLAN.RISCV64.imageBytes
  prefixLoaded : Loaded p s (prefixCode base).base Discv5.Model.PrefixEqual.RISCV64.linkedBytes
  textValid : ∀ r ∈ codeRegions base, r.Valid
  codeBelow : 7664 ≤ base.toNat
  alignment : base.toNat % 4 = 0
  scratchReg : s.regs.get? .x10 = some (scratchBase s)
  enrReg : s.regs.get? .x11 = some (enrBase s)
  recordReg : s.regs.get? .x12 = some (recordBase s)
  stackReg : s.regs.get? .x2 = some (stackPointer s)
  stackBelow : 256 ≤ (stackPointer s).toNat
  stackAligned : (stackPointer s).toNat % 16 = 0
  scratchAligned : (scratchBase s).toNat % 8 = 0
  enrAligned : (enrBase s).toNat % 8 = 0
  recordAligned : (recordBase s).toNat % 8 = 0
  stateAligned : (stateBase p s).toNat % 8 = 0
  stateExtent : (stateBase p s).toNat + 2096 + 442 * 448 ≤ 2^64
  bufferExtent : (recordBase s).toNat + recordSize p s ≤ 2^64
  payloadAfterHeader : 24 ≤ (payloadOffset p s).toNat
  payloadFit : (payloadOffset p s).toNat + recordLength p s ≤ recordSize p s
  recordBound : 0 < recordLength p s ∧ recordLength p s ≤ 300
  provenance : CheckedProvenance (decodedRecord p s enr)
  endpointFields : ∃ ip ip6 udp udp6, Discv5.ENREndpoint.DecodedLayout enr
    (Discv5.ENREndpoint.RISCV64.fields (view p s) (enrBase s)) ip ip6 udp udp6
  sequence : mappedBytes (view p s) (enrBase s + 72#64) 8 = BitVec.ofNat 64 enr.seq.toNat
  prefix4 : (tableView p s).policy.ipv4Prefix.toNat ≤ 32
  prefix6 : (tableView p s).policy.ipv6Prefix.toNat ≤ 128
  readValid : ∀ r ∈ readRegions p s, r.Valid
  writeValid : ∀ r ∈ writeRegions p s, r.Valid
  stackApart : ∀ r ∈ [scratch s, enrInput s, recordHeader s, recordPayload p s, stateHeader p s,
    tableLoan p s] ++ codeRegions base, (stack s).Disjoint r
  outputApart : ∀ output ∈ [tableLoan p s, refreshLoan p s], ∀ input ∈
    [scratch s, enrInput s, recordHeader s, recordPayload p s, stack s] ++ codeRegions base, output.Disjoint input
  saved : ∀ i < 13, ∃ value, savedGpr s i = some value
  linkReg : s.regs.get? .x1 = some (continuation s)
  linkAligned : (continuation s).toNat % 2 = 0
  linkExecutable : p.executable (continuation s)
  linkOutside : ¬Text base (continuation s)
  linkPreserved : ∀ i < 4, ¬Writable p s (continuation s + BitVec.ofNat 64 i)
  platform : Boundary p s base

end Discv5.NodeAdd.RISCV64
