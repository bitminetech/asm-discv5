import Models.Discv5SetEndpointX86_64
import Requirements.Discv5EntrySetX86_64
import Requirements.Discv5StoreBEX86_64

namespace Discv5.SetEndpoint.X86_64
open X86 Discv5.Baseline

abbrev Grants := Discv5.Copy.X86_64.Grants

def expectedIP : Int × List UInt8 := (-3724, [0x69,0x70])
def expectedUDP : Int × List UInt8 := (-3720, [0x75,0x64,0x70])
def expectedIP6 : Int × List UInt8 := (-3716, [0x69,0x70,0x36])
def expectedUDP6 : Int × List UInt8 := (-3712, [0x75,0x64,0x70,0x36])
def literalBindings := [expectedIP,expectedUDP,expectedIP6,expectedUDP6]
def literalRegion (base : Address) (datum : Int × List UInt8) : Region :=
  ⟨base + BitVec.ofInt 64 datum.1, datum.2.length⟩
def literals (s : Cpu) := literalBindings.map (literalRegion s.rip)
def literalLoaded (s : Cpu) : Prop := ∀ datum ∈ literalBindings, ∀ i < datum.2.length,
  s.mem.read ((literalRegion s.rip datum).base + BitVec.ofNat 64 i) = datum.2[i]!.toBitVec

def stateAddress (s : Cpu) := s.regs.rdi
def endpointRegion (s : Cpu) : Region := ⟨s.regs.rsi,32⟩
def family (s : Cpu) := s.mem.readSize .q ((endpointRegion s).base + 8#64)
def port (s : Cpu) := s.mem.readSize .q (endpointRegion s).base
def stack (s : Cpu) : Region := ⟨s.regs.rsp - 160#64,160⟩
def returnSlot (s : Cpu) : Region := ⟨s.regs.rsp,8⟩
def continuation (s : Cpu) := s.mem.readSize .q s.regs.rsp
def table (s : Cpu) := Discv5.EntrySet.X86_64.table s
def callerCode (s : Cpu) : Region := ⟨s.rip,Image.x86_64.length⟩
def entryCode (s : Cpu) : Region := ⟨entrySetTarget s.rip,Discv5.EntrySet.Image.x86_64.length⟩
def copyCode (s : Cpu) : Region := ⟨Discv5.EntrySet.X86_64.copyTarget (entrySetTarget s.rip),Discv5.Copy.Image.x86_64.length⟩
def storeCode (s : Cpu) : Region := ⟨storeBETarget s.rip,Discv5.StoreBE.X86_64.imageBytes.length⟩
def codeRegions (s : Cpu) := [callerCode s,entryCode s,copyCode s,storeCode s]
def readRegions (s : Cpu) := [stack s,returnSlot s,table s,endpointRegion s] ++ literals s
def writeRegions (s : Cpu) := [stack s,table s]
def ipBytes (s : Cpu) (n : Nat) : Vector UInt8 n :=
  Vector.ofFn (fun i => UInt8.ofBitVec (s.mem.read ((endpointRegion s).base + 16#64 + BitVec.ofNat 64 i.val)))
def requestedEntries (s : Cpu) : List Discv5.EntrySet.Entry :=
  if family s = 4#64 then abiIPv4Entries (ipBytes s 4) (port s)
  else if family s = 6#64 then abiIPv6Entries (ipBytes s 16) (port s) else []

structure Entry (loan : Grants) (s : Cpu) : Prop where
  live : s.ms = none
  callerImage : ImageLoaded s.rip s.mem
  entryImage : Discv5.EntrySet.X86_64.ImageLoaded (entrySetTarget s.rip) s.mem
  copyImage : Discv5.Copy.X86_64.ImageLoaded (Discv5.EntrySet.X86_64.copyTarget (entrySetTarget s.rip)) s.mem
  storeImage : Discv5.StoreBE.X86_64.ImageLoaded (storeBETarget s.rip) s.mem
  constants : literalLoaded s
  below : 5872 ≤ s.rip.toNat
  stackLower : 160 ≤ s.regs.rsp.toNat
  stackUpper : s.regs.rsp.toNat + 8 ≤ 2^64
  stackAligned : s.regs.rsp.toNat % 16 = 8
  directionClear : s.flags.df = false
  stateValid : (stateAddress s).toNat + Discv5.EntrySet.entriesOffset +
    Discv5.EntrySet.capacity * Discv5.EntrySet.slotSize ≤ 2^64
  countBound : Discv5.EntrySet.X86_64.count s ≤ Discv5.EntrySet.capacity
  slotsValid : ∀ entry ∈ Discv5.EntrySet.X86_64.oldEntries s, entry.Valid
  sorted : (Discv5.EntrySet.X86_64.oldEntries s).Pairwise
    (fun a b => EthLib.Networking.Enr.keyLt a.enrPair.1 b.enrPair.1)
  textValid : ∀ r ∈ codeRegions s, r.Valid
  readValid : ∀ r ∈ readRegions s, r.Valid
  readGranted : ∀ r ∈ readRegions s, ∀ a, r.Contains a → loan.readable a
  readCanonical : ∀ r ∈ readRegions s, ∀ a, r.Contains a → canonical a = true
  writeGranted : ∀ r ∈ writeRegions s, ∀ a, r.Contains a → loan.writable a
  textGranted : ∀ r ∈ codeRegions s, ∀ a, r.Contains a → loan.executable a ∧ canonical a = true
  stackApart : ∀ r ∈ [returnSlot s,table s,endpointRegion s] ++ codeRegions s ++ literals s, (stack s).Disjoint r
  tableApart : ∀ r ∈ [returnSlot s,endpointRegion s] ++ codeRegions s ++ literals s, (table s).Disjoint r
  returnOutside : ∀ r ∈ codeRegions s, ¬r.Contains (continuation s)
  returnExecutable : loan.executable (continuation s)
  returnCanonical : canonical (continuation s) = true

structure Access where
  fetch : Address
  width : Nat
  read : Option (Address × Nat) := none
  write : Option (Address × Nat) := none

def observe (s : Cpu) (i : Instr) : Access :=
  let next := s.rip + BitVec.ofNat 64 i.len
  match i.op with
  | .mov .q (.reg _) (.mem a) => ⟨s.rip,i.len,some (a.addr s next,8),none⟩
  | .push .q _ | .call (.rel _) => ⟨s.rip,i.len,none,some (s.regs.rsp-8#64,8)⟩
  | .pop .q _ | .ret => ⟨s.rip,i.len,some (s.regs.rsp,8),none⟩
  | _ => ⟨s.rip,i.len,none,none⟩

inductive Event where
  | caller (access : Access)
  | entrySet (event : Discv5.EntrySet.X86_64.Event)
  | storeBE (event : Discv5.StoreBE.X86_64.Observation)

def EntryCall (i : Site) : Prop := i = 18 ∨ i = 30 ∨ i = 49
inductive Replay (loan : Grants) (base stop : Address) : Cpu → List Event → Cpu → Prop where
  | done (s : Cpu) : Replay loan base stop s [] s
  | next {s t : Cpu} {events : List Event} (i : Site)
      (live : s.ms = none) (inside : s.rip ≠ stop) (pc : s.rip = sitePC base i)
      (fetched : fetch base s = some (instructionAt i))
      (tail : Replay loan base stop (step (instructionAt i) s) events t) :
      Replay loan base stop s (.caller (observe s (instructionAt i)) :: events) t
  | entrySet {s u t : Cpu} {events : List Event} {child : List Discv5.EntrySet.X86_64.Event}
      (i : Site) (site : EntryCall i) (pc : s.rip = entrySetTarget base)
      (link : Discv5.EntrySet.X86_64.continuation s = sitePC base i + 5#64)
      (ready : Discv5.EntrySet.X86_64.Entry loan s)
      (native : Discv5.EntrySet.X86_64.Completed s u child)
      (tail : Replay loan base stop u events t) :
      Replay loan base stop s (child.map Event.entrySet ++ events) t
  | storeBE {s u t : Cpu} {events : List Event} {child : List Discv5.StoreBE.X86_64.Observation}
      (pc : s.rip = storeBETarget base)
      (link : s.mem.readSize .q s.regs.rsp = sitePC base 43 + 5#64)
      (ready : Discv5.StoreBE.X86_64.Entry (storeBETarget base) s)
      (native : Discv5.StoreBE.X86_64.Call (storeBETarget base) s u child)
      (tail : Replay loan base stop u events t) :
      Replay loan base stop s (child.map Event.storeBE ++ events) t

def Completed (loan : Grants) (s t : Cpu) (events : List Event) : Prop :=
  Replay loan s.rip (continuation s) s events t ∧ t.rip = continuation s ∧ t.ms = none

end Discv5.SetEndpoint.X86_64
