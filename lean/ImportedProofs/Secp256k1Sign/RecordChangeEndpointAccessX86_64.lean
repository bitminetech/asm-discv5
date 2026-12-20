import ImportedProofs.Secp256k1Sign.RecordChangePayloadX86_64

namespace Discv5.RecordChange.X86_64.EndpointAccess

open X86 Discv5.Baseline
open Discv5.RecordBuild (Input)
open Discv5.SetEndpoint.X86_64

set_option maxHeartbeats 3000000
set_option maxRecDepth 32000

structure Layout where
  ip : Address
  sp : Address
  root : Address
  back : Address
  endpoint : Address

def layout (s : Cpu) : Layout :=
  ⟨s.rip, s.regs.rsp, stateAddress s, continuation s,
    (endpointRegion s).base⟩

namespace Layout

def stack (l : Layout) : Region := ⟨l.sp - 160#64,160⟩

def table (l : Layout) : Region := ⟨l.root + 496,1544⟩

def returnSlot (l : Layout) : Region := ⟨l.sp,8⟩

def endpointRegion (l : Layout) : Region := ⟨l.endpoint,32⟩

def callerCode (l : Layout) : Region := ⟨l.ip,Discv5.SetEndpoint.Image.x86_64.length⟩

def entryCode (l : Layout) : Region := ⟨entrySetTarget l.ip,Discv5.EntrySet.Image.x86_64.length⟩

def storeCode (l : Layout) : Region := ⟨storeBETarget l.ip,Discv5.StoreBE.X86_64.imageBytes.length⟩

def copyCode (l : Layout) : Region := ⟨Discv5.EntrySet.X86_64.copyTarget (entrySetTarget l.ip),Discv5.Copy.Image.x86_64.length⟩

def literals (l : Layout) : List Region := literalBindings.map (literalRegion l.ip)

def readRegions (l : Layout) : List Region := [l.stack,l.returnSlot,l.table,l.endpointRegion] ++ l.literals

def writeRegions (l : Layout) : List Region := [l.stack,l.table]

def codeRegions (l : Layout) : List Region := [l.callerCode,l.entryCode,l.copyCode,l.storeCode]

def loadedConstants (l : Layout) (memory : Mem) : Prop :=
  ∀ datum ∈ literalBindings, ∀ i < datum.2.length,
    memory.read ((literalRegion l.ip datum).base + BitVec.ofNat 64 i) = datum.2[i]!.toBitVec

end Layout

structure Grant (loan : Grants) (memory : Mem) (l : Layout) : Prop where
  callerImage : ImageLoaded l.ip memory
  entryImage : Discv5.EntrySet.X86_64.ImageLoaded (entrySetTarget l.ip) memory
  copyImage : Discv5.Copy.X86_64.ImageLoaded (Discv5.EntrySet.X86_64.copyTarget (entrySetTarget l.ip)) memory
  storeImage : Discv5.StoreBE.X86_64.ImageLoaded (storeBETarget l.ip) memory
  constants : l.loadedConstants memory
  below : 5872 ≤ l.ip.toNat
  stackLower : 160 ≤ l.sp.toNat
  stackUpper : l.sp.toNat + 8 ≤ 2^64
  stackAligned : l.sp.toNat % 16 = 8
  stateValid : (l.root).toNat + Discv5.EntrySet.entriesOffset +
    Discv5.EntrySet.capacity * Discv5.EntrySet.slotSize ≤ 2^64
  textValid : ∀ r ∈ l.codeRegions, r.Valid
  readValid : ∀ r ∈ l.readRegions, r.Valid
  readGranted : ∀ r ∈ l.readRegions, ∀ a, r.Contains a → loan.readable a
  readCanonical : ∀ r ∈ l.readRegions, ∀ a, r.Contains a → canonical a = true
  writeGranted : ∀ r ∈ l.writeRegions, ∀ a, r.Contains a → loan.writable a
  textGranted : ∀ r ∈ l.codeRegions, ∀ a, r.Contains a → loan.executable a ∧ canonical a = true
  stackApart : ∀ r ∈ [l.returnSlot,l.table,l.endpointRegion] ++ l.codeRegions ++ l.literals, (l.stack).Disjoint r
  tableApart : ∀ r ∈ [l.returnSlot,l.endpointRegion] ++ l.codeRegions ++ l.literals, (l.table).Disjoint r
  returnOutside : ∀ r ∈ l.codeRegions, ¬r.Contains (l.back)
  returnExecutable : loan.executable (l.back)
  returnCanonical : canonical (l.back) = true

variable {s : Cpu} {loan : Grants} {m : Arm64.Memory} {x : Input} {sk : Vector UInt8 32}

theorem establish (g : Grant loan s.mem (layout s))
    (h : Incoming m x sk s)
    (live : s.ms = none)
    (forward : s.flags.df = false) :
    Entry loan s := by
  obtain ⟨countOk,slots,sorted⟩ := h.valid
  exact ⟨live,g.callerImage,g.entryImage,g.copyImage,g.storeImage,
    g.constants,g.below,g.stackLower,g.stackUpper,g.stackAligned,
    forward,g.stateValid,countOk,slots,sorted,
    g.textValid,g.readValid,g.readGranted,g.readCanonical,g.writeGranted,
    g.textGranted,g.stackApart,g.tableApart,g.returnOutside,g.returnExecutable,
    g.returnCanonical⟩

end Discv5.RecordChange.X86_64.EndpointAccess
