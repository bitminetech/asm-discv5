import Models.Discv5NodeRemoveRISCV64Replay
import Reference.Discv5NodeRemove
import Models.RISCV64RAMFrame
import Models.Discv5StoreBERISCV64RAM
import Models.Discv5ENREndpointRISCV64RAM

noncomputable section

namespace Discv5.Model.NodeRemove.RISCV64

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM
open Discv5.LoadBE.RISCV64 (Machine)
open Discv5.StoreBE.RISCV64 (OrdinaryByteWrite patchRAM)
open Discv5.ENREndpoint.RISCV64 (OrdinaryWrite writeRAM)
open Discv5.Reference.NodeCount (slots slotSize slotAddress)
open Discv5.Reference.NodeRemove (Store)

structure Placement where
  backing : Address → Address
  executable : Address → Prop
  readable : Address → Prop
  writable : Address → Prop

def physicalByte (s : Machine) (address : Address) : BitVec 8 :=
  (s.mem[address.toNat]?).getD 0

def Placement.mapping (place : Placement) (s : Machine) : LinuxMapping where
  byteAt address := physicalByte s (place.backing address)
  executable := place.executable
  readable := place.readable

def owned (place : Placement) (table : Region) (p : Address) : Prop :=
  ∃ v, table.Contains v ∧ place.backing v = p

def Stable (place : Placement) (table : Region) (initial current : Machine) : Prop :=
  Preserves initial current ∧ RAMFrame (owned place table) initial current

structure LinuxBoundary (place : Placement) (initial : Machine) (base : Address)
    (context table : Region) : Prop where
  user : initial.regs.get? .cur_privilege = some .User
  profile : ∀ s, Stable place table initial s →
    (currentlyEnabled .Ext_Zca).run s = .ok true s ∧
    (currentlyEnabled .Ext_Zicfilp).run s = .ok false s
  fetchRAM : ∀ s, Stable place table initial s → ∀ address width,
    (width = 2 ∨ width = 4) → Span ⟨base, executableExtent⟩ address width →
    ReadAt (place.mapping s) s address (place.backing address) width (.InstructionFetch ())
  dataRAM : ∀ s, Stable place table initial s → ∀ address width,
    (width = 1 ∨ width = 8) → address.toNat % width = 0 → authorizes context table address width →
    ReadAt (place.mapping s) s address (place.backing address) width (.Load .Data)
  storeByte : ∀ s, Stable place table initial s → ∀ address, table.Contains address →
    OrdinaryByteWrite s address (place.backing address)
  storeWord : ∀ s, Stable place table initial s → ∀ address,
    address.toNat % 8 = 0 → Span table address 8 → OrdinaryWrite s address (place.backing address) 8
  storeContiguous : ∀ a, a.toNat % 8 = 0 → Span table a 8 →
    ∀ i < 8, place.backing (a + BitVec.ofNat 64 i) = place.backing a + BitVec.ofNat 64 i
  writeInjective : ∀ v w, table.Contains v → table.Contains w → place.backing v = place.backing w → v = w
  protectedBacking : ∀ v, (⟨base, executableExtent⟩ : Region).Contains v ∨ context.Contains v →
    ¬owned place table (place.backing v)
  addressUnmasked : ∀ s, Stable place table initial s → ∀ a w, authorizes context table a w →
    (transform_effective_address (.Virtaddr a) (.Load .Data)).run s = .ok (.Virtaddr a) s
  status : ∃ bits, initial.regs.get? .mstatus = some bits ∧ _get_Mstatus_MPRV bits = 0#1
  translation : ∀ s, Stable place table initial s → ∃ mode,
    (translationMode .User).run s = .ok mode s
  executeGrant : ∀ address, (⟨base, executableExtent⟩ : Region).Contains address → place.executable address
  readGrant : ∀ address, context.Contains address ∨ table.Contains address → place.readable address
  writeGrant : ∀ address, table.Contains address → place.writable address

structure ReplayEnvironment (place : Placement) (initial : Machine) (base : Address)
    (context table : Region) : Prop where
  platform : LinuxBoundary place initial base context table
  image : ImageMapped (place.mapping initial) base
  valid : (⟨base, executableExtent⟩ : Region).Valid
  aligned : base.toNat % 4 = 0

def contextRegion (s : Machine) : Region := ⟨scratch s, 32⟩
def tableRegion (place : Placement) (s : Machine) : Region :=
  ⟨tableBase (place.mapping s) s, slots * slotSize⟩

def initialMarker (place : Placement) (s : Machine) : BitVec 8 :=
  (place.mapping s).byteAt (removed s + 104#64)
def initialBucket (place : Placement) (s : Machine) : BitVec 8 :=
  (place.mapping s).byteAt (removed s + 105#64)
def currentTime (place : Placement) (s : Machine) : Address :=
  mappedBytes (place.mapping s) (scratch s + 24#64) 8
def clear (place : Placement) (s : Machine) : Machine :=
  patchRAM s (place.backing (removed s + 104#64)) 0
def inputData (place : Placement) (s : Machine) :=
  slotAt (place.mapping s) (tableBase (place.mapping s) s)

structure CallEntry (place : Placement) (s : Machine) (index : Nat) : Prop where
  env : ReplayEnvironment place s (pc s) (contextRegion s) (tableRegion place s)
  start : s.regs.get? .PC = some (pc s)
  contextReg : s.regs.get? .x10 = some (scratch s)
  removedReg : s.regs.get? .x11 = some (removed s)
  linkReg : s.regs.get? .x1 = some (link s)
  linkAligned : Sail.BitVec.access (link s) 0 = 0#1
  selected : removed s = slotAddress (tableBase (place.mapping s) s) index
  inside : index < slots
  contextValid : (contextRegion s).Valid
  tableValid : (tableRegion place s).Valid
  contextAligned : (scratch s).toNat % 8 = 0
  tableAligned : (tableBase (place.mapping s) s).toNat % 8 = 0
  tableNonzero : tableBase (place.mapping s) s ≠ 0#64

/-- The mathematical stores are applied to the same ordinary backing proven
by Sail translation. The virtual addresses and values are chosen by the
reference algorithm. -/
def applyStore (place : Placement) (s : Machine) : Store → Machine
  | .byte addr value => patchRAM s (place.backing addr) value
  | .word addr value => writeRAM s (place.backing addr) 8 value

end Discv5.Model.NodeRemove.RISCV64
