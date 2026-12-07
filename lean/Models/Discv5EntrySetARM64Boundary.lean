import Models.Discv5EntrySetARM64
import Requirements.Discv5CopyARM64

namespace Discv5.EntrySet.ARM64

open Arm64 Discv5.Baseline
open Discv5.Bucket.ARM64 (Access)

def stateAddress (s : State) : Address := s.readReg64 .x0
def keyLength (s : State) : Nat := (s.readReg64 .x2).toNat
def valueLength (s : State) : Nat := (s.readReg64 .x4).toNat
def keyLoan (s : State) : Region := ⟨s.readReg64 .x1, keyLength s⟩
def valueLoan (s : State) : Region := ⟨s.readReg64 .x3, valueLength s⟩
def stack (s : State) : Region := ⟨s.sp - 96#64, 96⟩
def continuation (s : State) : Address := s.readReg64 .lr

def countAddress (s : State) : Address := stateAddress s + BitVec.ofNat 64 countOffset
def tableAddress (s : State) : Address := stateAddress s + BitVec.ofNat 64 entriesOffset
def count (s : State) : Nat := (s.mem.read64 (countAddress s)).toNat

def table (s : State) : Region := ⟨countAddress s, 8 + capacity * slotSize⟩
def code (s : State) : Region := ⟨s.pc, 324⟩
def copyCode (s : State) : Region := ⟨copyPC s.pc, 48⟩
def slotAddress (s : State) (i : Nat) : Address := tableAddress s + BitVec.ofNat 64 (slotSize * i)

def readBytes (m : Memory) (address : Address) (n : Nat) : List UInt8 :=
  (Discv5.Copy.ARM64.readBytes m address n).map (fun b => UInt8.ofNat b.toNat)

def oldByte (initial : State) (m : Memory) (i offset : Nat) : UInt8 :=
  UInt8.ofNat (m.read8 (slotAddress initial i + BitVec.ofNat 64 offset)).toNat

def readSlot (initial : State) (m : Memory) (i : Nat) : Discv5.EntrySet.Entry :=
  ⟨readBytes m (slotAddress initial i + BitVec.ofNat 64 keyOffset) (oldByte initial m i 0).toNat,
   readBytes m (slotAddress initial i + BitVec.ofNat 64 valueOffset) (oldByte initial m i 1).toNat⟩

def entries (initial : State) (m : Memory) (n : Nat) : List Discv5.EntrySet.Entry :=
  (List.range n).map (readSlot initial m)

def input (s : State) : Discv5.EntrySet.Entry :=
  ⟨readBytes s.mem (keyLoan s).base (keyLoan s).size, readBytes s.mem (valueLoan s).base (valueLoan s).size⟩

def oldEntries (s : State) : List Discv5.EntrySet.Entry := entries s s.mem (count s)

def readRegions (s : State) : List Region := [stack s, table s, keyLoan s, valueLoan s]
def writeRegions (s : State) : List Region := [stack s, table s]
def textRegions (s : State) : List Region := [code s, copyCode s]

/-- The caller supplies the initialized ENR entry table and disjoint stable
source byte spans. It owns all sixteen record slots and the ordinary private
stack. ENR keys, table occupancy and lengths are public. Values and inactive
bytes need not be public. The read/write grants cover the native accesses,
including the full 96-byte copies used to shift active entries. -/
structure Entry (s : State) : Prop where
  running : s.status = .Running
  callerImage : ImageLoaded s.pc s.mem
  copyImage : Discv5.Copy.ARM64.ImageLoaded (copyPC s.pc) s.mem
  below : 5104 ≤ s.pc.toNat
  codeValid : ∀ r ∈ textRegions s, r.Valid
  codeDisjoint : (code s).Disjoint (copyCode s)
  spAligned : s.sp.toNat % 16 = 0
  stackLower : 96 ≤ s.sp.toNat
  stateValid : (stateAddress s).toNat + entriesOffset + capacity * slotSize ≤ 2 ^ 64
  stateAligned : (stateAddress s).toNat % 8 = 0
  keySize : 0 < keyLength s ∧ keyLength s ≤ keyCapacity
  valueSize : valueLength s ≤ valueCapacity
  countBound : count s ≤ capacity
  slotsValid : ∀ entry ∈ oldEntries s, entry.Valid
  sorted : (oldEntries s).Pairwise (fun a b => EthLib.Networking.Enr.keyLt a.enrPair.1 b.enrPair.1)
  readValid : ∀ r ∈ readRegions s, r.Valid
  readGrant : ∀ r ∈ readRegions s, s.mem.canRead r.base r.size = true
  writeGrant : ∀ r ∈ writeRegions s, s.mem.canWrite r.base r.size = true
  stackApart : ∀ r ∈ [table s, keyLoan s, valueLoan s, code s, copyCode s], (stack s).Disjoint r
  tableApart : ∀ r ∈ [keyLoan s, valueLoan s, code s, copyCode s], (table s).Disjoint r
  returnAligned : (continuation s).toNat % 4 = 0
  returnExec : s.mem.canExec (continuation s) 4 = true
  returnOutside : ∀ r ∈ textRegions s, ¬ r.Contains (continuation s)
  returnPreserved : ∀ r ∈ writeRegions s, ∀ i < 4, ¬ r.Contains (continuation s + BitVec.ofNat 64 i)

/-- Only the three linked BL instructions may introduce an out-of-line copy.
Native caller events and copy observations retain fetch and data addresses. -/
inductive Event where
  | caller (observed : Access)
  | copy (observed : Discv5.Copy.ARM64.Observation)

def CopySite (i : Site) : Prop := i = 52 ∨ i = 66 ∨ i = 70

inductive Replay (base stop : Address) : State → List Event → State → Prop where
  | done (s : State) : Replay base stop s [] s
  | next {s t : State} {events : List Event} (i : Site)
      (live : s.status = .Running) (inside : s.pc ≠ stop)
      (pc : s.pc = sitePC base i)
      (fetch : (program base).fetchMem s.mem s.pc = some instructions[i.val]!)
      (rest : Replay base stop ((program base).evalInst instructions[i.val]! s) events t) :
      Replay base stop s (.caller (observe s instructions[i.val]!) :: events) t
  | copy {s u t : State} {events : List Event} {copied : List Discv5.Copy.ARM64.Observation}
      (site : Site) (callSite : CopySite site) (pc : s.pc = copyPC base)
      (link : Discv5.Copy.ARM64.continuation s = sitePC base site + 4)
      (native : Discv5.Copy.ARM64.Completed s u copied)
      (rest : Replay base stop u events t) :
      Replay base stop s (copied.map Event.copy ++ events) t

def Completed (s t : State) (events : List Event) : Prop :=
  Replay s.pc (continuation s) s events t ∧ t.pc = continuation s ∧ t.status = .Running

def CheckedCopy := Discv5.Baseline.Equal Discv5.Copy.ARM64.requirements

end Discv5.EntrySet.ARM64
