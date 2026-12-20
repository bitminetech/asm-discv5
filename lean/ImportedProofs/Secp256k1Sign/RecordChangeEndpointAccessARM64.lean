import ImportedProofs.Secp256k1Sign.RecordChangePayloadARM64

namespace Discv5.RecordChange.ARM64.EndpointAccess

open Arm64 Discv5.Baseline
open Discv5.RecordBuild (Input)
open Discv5.SetEndpoint.ARM64

set_option maxHeartbeats 3000000
set_option maxRecDepth 32000

structure Layout where
  ip : Address
  sp : Address
  root : Address
  back : Address
  endpoint : Address

def layout (s : State) : Layout :=
  ⟨s.pc, s.sp, EntrySet.ARM64.stateAddress s, continuation s,
    (endpointRegion s).base⟩

namespace Layout

def stack (l : Layout) : Region := ⟨l.sp - 208#64,208⟩

def table (l : Layout) : Region := ⟨l.root + 496,1544⟩

def endpointRegion (l : Layout) : Region := ⟨l.endpoint,32⟩

def callerCode (l : Layout) : Region := ⟨l.ip,236⟩

def entryCode (l : Layout) : Region := ⟨entrySetPC l.ip,324⟩

def storeCode (l : Layout) : Region := ⟨storeBEPC l.ip,28⟩

def copyCode (l : Layout) : Region := ⟨Discv5.EntrySet.ARM64.copyPC (entrySetPC l.ip),48⟩

def literals (l : Layout) : List Region := literalBindings.map (literalRegion l.ip)

def readRegions (l : Layout) : List Region := [l.stack,l.table,l.endpointRegion] ++ l.literals

def writeRegions (l : Layout) : List Region := [l.stack,l.table]

def textRegions (l : Layout) : List Region := [l.callerCode,l.entryCode,l.storeCode,l.copyCode]

def loadedConstants (l : Layout) (memory : Memory) : Prop :=
  ∀ datum ∈ literalBindings, ∀ i < datum.2.length,
    memory.read8 ((literalRegion l.ip datum).base + BitVec.ofNat 64 i) = datum.2[i]!.toBitVec

end Layout

structure Grant (memory : Memory) (l : Layout) : Prop where
  callerImage : ImageLoaded l.ip memory
  tableImage : Discv5.EntrySet.ARM64.ImageLoaded (entrySetPC l.ip) memory
  copyImage : Discv5.Copy.ARM64.ImageLoaded (Discv5.EntrySet.ARM64.copyPC (entrySetPC l.ip)) memory
  storeImage : Discv5.StoreBE.ARM64.HasImage (storeBEPC l.ip) memory
  constants : l.loadedConstants memory
  below : 5760 ≤ l.ip.toNat
  codeValid : ∀ r ∈ l.textRegions, r.Valid
  stackAligned : l.sp.toNat % 16 = 0
  stackLower : 208 ≤ l.sp.toNat
  stateValid : (l.root).toNat + Discv5.EntrySet.entriesOffset +
    Discv5.EntrySet.capacity * Discv5.EntrySet.slotSize ≤ 2^64
  stateAligned : (l.root).toNat % 8 = 0
  readValid : ∀ r ∈ l.readRegions, r.Valid
  readGrant : ∀ r ∈ l.readRegions, memory.canRead r.base r.size = true
  writeGrant : ∀ r ∈ l.writeRegions, memory.canWrite r.base r.size = true
  stackApart : ∀ r ∈ [l.table,l.endpointRegion] ++ l.textRegions ++ l.literals, (l.stack).Disjoint r
  tableApart : ∀ r ∈ [l.endpointRegion] ++ l.textRegions ++ l.literals, (l.table).Disjoint r
  returnAligned : (l.back).toNat % 4 = 0
  returnExec : memory.canExec (l.back) 4 = true
  returnOutside : ∀ r ∈ l.textRegions, ¬ r.Contains (l.back)
  returnPreserved : ∀ r ∈ l.writeRegions, ∀ i < 4, ¬ r.Contains (l.back + BitVec.ofNat 64 i)

variable {s : State} {m : Arm64.Memory} {x : Input} {sk : Vector UInt8 32}

theorem establish (g : Grant s.mem (layout s))
    (h : Incoming m x sk s)
    (live : s.status = .Running) :
    Entry s := by
  obtain ⟨countOk,slots,sorted⟩ := h.valid
  exact ⟨live,g.callerImage,g.tableImage,g.copyImage,g.storeImage,
    g.constants,g.below,g.codeValid,g.stackAligned,g.stackLower,
    g.stateValid,g.stateAligned,countOk,slots,sorted,
    g.readValid,g.readGrant,g.writeGrant,g.stackApart,g.tableApart,
    g.returnAligned,g.returnExec,g.returnOutside,g.returnPreserved⟩

end Discv5.RecordChange.ARM64.EndpointAccess
