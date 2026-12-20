import ImportedProofs.Secp256k1Sign.RecordChangePayloadRISCV64

namespace Discv5.RecordChange.RISCV64.EndpointAccess

open LeanRV64D Discv5.Baseline
open Discv5.RecordBuild (Input)
open Discv5.SetEndpoint.RISCV64
open Discv5.LogDistance.RISCV64 (Machine link)
open Discv5.Bucket.RISCV64 (Placement savedGpr)

set_option maxHeartbeats 3000000
set_option maxRecDepth 32000

structure Layout where
  ip : Address
  sp : Address
  root : Address
  back : Address
  endpoint : Address

noncomputable def layout (s : Machine) (base : Address) : Layout :=
  ⟨base, stackPointer s, stateAddress s, link s,
    endpointAddress s⟩

namespace Layout

def stack (l : Layout) : Region := ⟨l.sp - 240#64,240⟩

def table (l : Layout) : Region := ⟨l.root + 496,1544⟩

def endpointRegion (l : Layout) : Region := ⟨l.endpoint,32⟩

def readRegions (l : Layout) : List Region := [l.stack,l.table,l.endpointRegion] ++ literals l.ip

def writeRegions (l : Layout) : List Region := [l.stack,l.table]

end Layout

structure Grant (p : Placement) (s : Machine) (l : Layout) : Prop where
  callerLoaded : Loaded p s l.ip Discv5.SetEndpoint.RISCV64.image
  entryLoaded : Loaded p s (entrySetPC l.ip) Discv5.EntrySet.Image.riscv64
  copyLoaded : Loaded p s (Discv5.EntrySet.RISCV64.copyPC (entrySetPC l.ip)) Discv5.Copy.Image.riscv64
  storeLoaded : Loaded p s (storeBEPC l.ip) (Discv5.StoreBE.RISCV64.imageBytes.map UInt8.ofBitVec)
  constants : literalLoaded p s l.ip
  textValid : ∀ r ∈ codeRegions l.ip, r.Valid
  below : 5008 ≤ l.ip.toNat
  alignment : l.ip.toNat % 4 = 0
  stackBelow : 240 ≤ (l.sp).toNat
  stackAligned : (l.sp).toNat % 16 = 0
  stateValid : (l.root).toNat + Discv5.EntrySet.entriesOffset +
    Discv5.EntrySet.capacity * Discv5.EntrySet.slotSize ≤ 2^64
  stateAligned : (l.root).toNat % 8 = 0
  endpointAligned : (l.endpoint).toNat % 8 = 0
  readValid : ∀ r ∈ l.readRegions, r.Valid
  stackApart : ∀ r ∈ [l.table,l.endpointRegion] ++ codeRegions l.ip ++ literals l.ip, (l.stack).Disjoint r
  tableApart : ∀ r ∈ [l.endpointRegion] ++ codeRegions l.ip ++ literals l.ip, (l.table).Disjoint r
  linkAligned : (l.back).toNat % 2 = 0
  linkExecutable : p.executable (l.back)
  linkOutside : ¬Text l.ip (l.back)

variable {s : Machine} {p : Placement} {base : Address} {m : Arm64.Memory} {x : Input} {sk : Vector UInt8 32}

theorem establish (g : Grant p s (layout s base))
    (h : Incoming m x sk p s)
    (ip : s.regs.get? .PC = some base)
    (rootReg : s.regs.get? .x10 = some (stateAddress s))
    (endpointPtr : s.regs.get? .x11 = some (endpointAddress s))
    (stackReg : s.regs.get? .x2 = some (stackPointer s))
    (saved : ∀ i < 13, ∃ value, savedGpr s i = some value)
    (linkReg : s.regs.get? .x1 = some (link s))
    (platform : Boundary p s base) :
    Entry p s base := by
  obtain ⟨countOk,slots,sorted⟩ := h.valid
  exact ⟨ip,g.callerLoaded,g.entryLoaded,g.copyLoaded,g.storeLoaded,
    g.constants,g.textValid,g.below,g.alignment,rootReg,
    endpointPtr,stackReg,g.stackBelow,g.stackAligned,g.stateValid,
    g.stateAligned,g.endpointAligned,countOk,slots,sorted,
    g.readValid,g.stackApart,g.tableApart,saved,linkReg,
    g.linkAligned,g.linkExecutable,g.linkOutside,platform⟩

end Discv5.RecordChange.RISCV64.EndpointAccess
