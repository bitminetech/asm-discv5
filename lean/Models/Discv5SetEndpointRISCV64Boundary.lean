import Models.Discv5SetEndpointRISCV64
import Reference.Discv5SetEndpointABI
import Requirements.Discv5EntrySetRISCV64
import Requirements.Discv5StoreBERISCV64

noncomputable section
namespace Discv5.SetEndpoint.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM
open Discv5.LogDistance.RISCV64 (Machine link)
open Discv5.Bucket.RISCV64 (Placement view savedGpr OrdinaryWordWrite)

def expectedIP : Int × List UInt8 := (-3068, [0x69,0x70])
def expectedUDP : Int × List UInt8 := (-3064, [0x75,0x64,0x70])
def expectedIP6 : Int × List UInt8 := (-3060, [0x69,0x70,0x36])
def expectedUDP6 : Int × List UInt8 := (-3056, [0x75,0x64,0x70,0x36])
def literalBindings := [expectedIP,expectedUDP,expectedIP6,expectedUDP6]
def literalRegion (base : Address) (datum : Int × List UInt8) : Region :=
  ⟨base + BitVec.ofInt 64 datum.1, datum.2.length⟩
def literals (base : Address) : List Region := literalBindings.map (literalRegion base)
def literalLoaded (p : Placement) (s : Machine) (base : Address) : Prop :=
  ∀ datum ∈ literalBindings, ∀ i < datum.2.length,
    (view p s).byteAt ((literalRegion base datum).base + BitVec.ofNat 64 i) = datum.2[i]!.toBitVec

def stateAddress (s : Machine) := Discv5.EntrySet.RISCV64.stateAddress s
def endpointAddress (s : Machine) : Address := (s.regs.get? .x11).getD 0
def endpointRegion (s : Machine) : Region := ⟨endpointAddress s,32⟩
def stackPointer (s : Machine) := Discv5.EntrySet.RISCV64.stackPointer s
def stack (s : Machine) : Region := ⟨stackPointer s - 240#64,240⟩
def localStack (s : Machine) : Region := ⟨stackPointer s - 128#64,128⟩
def spillSlot (s : Machine) (i : Nat) : Address :=
  (localStack s).base + BitVec.ofNat 64 (8 * i)
def table (s : Machine) := Discv5.EntrySet.RISCV64.table s
-- The last compressed instruction shares its four-byte fetch granule with
-- two bytes after the EntrySet symbol, as required by the registered child.
def entryCode (base : Address) : Region := ⟨entrySetPC base,256⟩
def copyCode (base : Address) : Region :=
  ⟨Discv5.EntrySet.RISCV64.copyPC (entrySetPC base),Discv5.Copy.Image.riscv64.length⟩
def storeCode (base : Address) : Region := ⟨storeBEPC base,Discv5.StoreBE.RISCV64.imageBytes.length⟩
def codeRegions (base : Address) := [callerCode base,entryCode base,copyCode base,storeCode base]
def readRegions (s : Machine) (base : Address) := [stack s,table s,endpointRegion s] ++ literals base
def writeRegions (s : Machine) := [stack s,table s]

def family (p : Placement) (s : Machine) : Address :=
  mappedBytes (view p s) (endpointAddress s + 8#64) 8
def port (p : Placement) (s : Machine) : Address := mappedBytes (view p s) (endpointAddress s) 8
def ipBytes (p : Placement) (s : Machine) (n : Nat) : Vector UInt8 n :=
  Vector.ofFn (fun i => UInt8.ofBitVec ((view p s).byteAt
    (endpointAddress s + 16#64 + BitVec.ofNat 64 i.val)))
def requestedEntries (p : Placement) (s : Machine) : List Discv5.EntrySet.Entry :=
  if family p s = 4#64 then abiIPv4Entries (ipBytes p s 4) (port p s)
  else if family p s = 6#64 then abiIPv6Entries (ipBytes p s 16) (port p s) else []

def Readable (s : Machine) (base a : Address) : Prop := ∃ r ∈ readRegions s base, r.Contains a
def Writable (s : Machine) (a : Address) : Prop := ∃ r ∈ writeRegions s, r.Contains a
def Text (base a : Address) : Prop := ∃ r ∈ codeRegions base, r.Contains a

def volatile : Register → Bool
  | .PC | .nextPC | .x1 | .x2 | .x5 | .x6 | .x7 | .x28 | .x29 | .x30 | .x31 |
    .x8 | .x9 | .x10 | .x11 | .x12 | .x13 | .x14 | .x15 | .x16 | .x17 |
    .x18 | .x19 | .x20 | .x21 | .x22 | .x23 | .x24 | .x25 | .x26 | .x27 => true
  | _ => false
structure Kept (s t : Machine) : Prop where
  registers : ∀ r, volatile r = false → t.regs.get? r = s.regs.get? r
  tags : t.tags = s.tags
  effects : t.sailOutput = s.sailOutput
  cycles : t.cycleCount = s.cycleCount
  choices : t.choiceState = s.choiceState
def Stable (p : Placement) (s t : Machine) : Prop := Kept s t ∧ RAMFrame p.ordinary s t

def Loaded (p : Placement) (s : Machine) (base : Address) (bs : List UInt8) : Prop :=
  ∀ i < bs.length, (view p s).byteAt (base+BitVec.ofNat 64 i) = bs[i]!.toBitVec

structure Boundary (p : Placement) (initial : Machine) (base : Address) : Prop where
  user : initial.regs.get? .cur_privilege = some .User
  profile : ∀ t, Kept initial t →
    (currentlyEnabled .Ext_Zca).run t = .ok true t ∧
    (currentlyEnabled .Ext_Zicfilp).run t = .ok false t ∧
    (currentlyEnabled .Ext_M).run t = .ok true t ∧
    (∃ enabled, (currentlyEnabled .Ext_Zmmul).run t = .ok enabled t)
  fetch : ∀ t, Stable p initial t → ∀ a n, (n=2 ∨ n=4) →
    (∀ i < n, Text base (a+BitVec.ofNat 64 i)) →
    ReadAt (view p t) t a (p.physical a) n (.InstructionFetch ())
  readByte : ∀ t, Stable p initial t → ∀ a, Readable initial base a →
    ReadAt (view p t) t a (p.physical a) 1 (.Load .Data)
  readWord : ∀ t, Stable p initial t → ∀ a, (∀ i < 8, Readable initial base (a+BitVec.ofNat 64 i)) →
    a.toNat % 8 = 0 → ReadAt (view p t) t a (p.physical a) 8 (.Load .Data)
  writeByte : ∀ t, Stable p initial t → ∀ a, Writable initial a →
    Discv5.StoreBE.RISCV64.OrdinaryByteWrite t a (p.physical a)
  writeWord : ∀ t, Stable p initial t → ∀ a, (∀ i < 8, Writable initial (a+BitVec.ofNat 64 i)) →
    a.toNat % 8 = 0 → OrdinaryWordWrite t a (p.physical a)
  addressUnmasked : ∀ t, Stable p initial t → ∀ a, Readable initial base a →
    (transform_effective_address (.Virtaddr a) (.Load .Data)).run t = .ok (.Virtaddr a) t
  dataProfile : ∀ t, Stable p initial t → ∃ status mode,
    t.regs.get? .mstatus = some status ∧ _get_Mstatus_MPRV status = 0#1 ∧
    (translationMode .User).run t = .ok mode t
  execGrant : ∀ a, Text base a → p.executable a ∧ p.ordinary (p.physical a)
  readGrant : ∀ a, Readable initial base a → p.readable a ∧ p.ordinary (p.physical a)
  writeGrant : ∀ a, Writable initial a → p.writable a ∧ p.ordinary (p.physical a)
  contiguous : ∀ a, (∀ j < 8, Writable initial (a+BitVec.ofNat 64 j)) → a.toNat % 8 = 0 →
    ∀ i < 8, p.physical (a+BitVec.ofNat 64 i) = p.physical a+BitVec.ofNat 64 i
  backingSeparate : ∀ a b, a ≠ b → Writable initial a → (Readable initial base b ∨ Writable initial b) →
    p.physical a ≠ p.physical b
  codeSeparate : ∀ a b, Writable initial a → Text base b → p.physical a ≠ p.physical b


structure Entry (p : Placement) (s : Machine) (base : Address) : Prop where
  pc : s.regs.get? .PC = some base
  callerLoaded : Loaded p s base image
  entryLoaded : Loaded p s (entrySetPC base) Discv5.EntrySet.Image.riscv64
  copyLoaded : Loaded p s (Discv5.EntrySet.RISCV64.copyPC (entrySetPC base)) Discv5.Copy.Image.riscv64
  storeLoaded : Loaded p s (storeBEPC base) (Discv5.StoreBE.RISCV64.imageBytes.map UInt8.ofBitVec)
  constants : literalLoaded p s base
  textValid : ∀ r ∈ codeRegions base, r.Valid
  below : 5008 ≤ base.toNat
  alignment : base.toNat % 4 = 0
  stateReg : s.regs.get? .x10 = some (stateAddress s)
  endpointReg : s.regs.get? .x11 = some (endpointAddress s)
  stackReg : s.regs.get? .x2 = some (stackPointer s)
  stackBelow : 240 ≤ (stackPointer s).toNat
  stackAligned : (stackPointer s).toNat % 16 = 0
  stateValid : (stateAddress s).toNat + Discv5.EntrySet.entriesOffset +
    Discv5.EntrySet.capacity * Discv5.EntrySet.slotSize ≤ 2^64
  stateAligned : (stateAddress s).toNat % 8 = 0
  endpointAligned : (endpointAddress s).toNat % 8 = 0
  countBound : Discv5.EntrySet.RISCV64.count p s ≤ Discv5.EntrySet.capacity
  slotsValid : ∀ e ∈ Discv5.EntrySet.RISCV64.oldEntries p s, e.Valid
  sorted : (Discv5.EntrySet.RISCV64.oldEntries p s).Pairwise
    (fun a b => EthLib.Networking.Enr.keyLt a.enrPair.1 b.enrPair.1)
  readValid : ∀ r ∈ readRegions s base, r.Valid
  stackApart : ∀ r ∈ [table s,endpointRegion s] ++ codeRegions base ++ literals base, (stack s).Disjoint r
  tableApart : ∀ r ∈ [endpointRegion s] ++ codeRegions base ++ literals base, (table s).Disjoint r
  saved : ∀ i < 13, ∃ value, savedGpr s i = some value
  linkReg : s.regs.get? .x1 = some (link s)
  linkAligned : (link s).toNat % 2 = 0
  linkExecutable : p.executable (link s)
  linkOutside : ¬Text base (link s)
  platform : Boundary p s base

end Discv5.SetEndpoint.RISCV64
