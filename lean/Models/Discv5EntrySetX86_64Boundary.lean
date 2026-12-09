import Models.Discv5EntrySetX86_64
import Requirements.Discv5CopyX86_64

namespace Discv5.EntrySet.X86_64

open X86 Discv5.Baseline

abbrev Grants := Discv5.Copy.X86_64.Grants

def stateAddress (s : Cpu) : Address := s.regs.rdi
def keyLength (s : Cpu) : Nat := s.regs.rdx.toNat
def valueLength (s : Cpu) : Nat := s.regs.r8.toNat
def keyLoan (s : Cpu) : Region := ⟨s.regs.rsi, keyLength s⟩
def valueLoan (s : Cpu) : Region := ⟨s.regs.rcx, valueLength s⟩
def frame (s : Cpu) : Address := s.regs.rsp - 72#64
def stack (s : Cpu) : Region := ⟨s.regs.rsp - 80#64, 80⟩
def returnSlot (s : Cpu) : Region := ⟨s.regs.rsp, 8⟩
def continuation (s : Cpu) : Address := s.mem.readSize .q s.regs.rsp
def countAddress (s : Cpu) : Address := stateAddress s + BitVec.ofNat 64 countOffset
def entriesAddress (s : Cpu) : Address := stateAddress s + BitVec.ofNat 64 entriesOffset
def slotAddress (s : Cpu) (i : Nat) : Address := entriesAddress s + BitVec.ofNat 64 (i*slotSize)
def count (s : Cpu) : Nat := (s.mem.readSize .q (countAddress s)).toNat
def table (s : Cpu) : Region := ⟨countAddress s, 8 + capacity*slotSize⟩
def callerCode (s : Cpu) : Region := ⟨s.rip, Image.x86_64.length⟩
def copyCode (s : Cpu) : Region := ⟨copyTarget s.rip, Discv5.Copy.Image.x86_64.length⟩

def byteList (m : Mem) (base : Address) (n : Nat) : List UInt8 :=
  (List.range n).map (fun i => UInt8.ofBitVec (m.read (base+BitVec.ofNat 64 i)))

def slotByte (s : Cpu) (m : Mem) (i off : Nat) : UInt8 :=
  UInt8.ofBitVec (m.read (slotAddress s i + BitVec.ofNat 64 off))

def readSlot (s : Cpu) (m : Mem) (i : Nat) : Discv5.EntrySet.Entry :=
  ⟨byteList m (slotAddress s i + BitVec.ofNat 64 keyOffset) (slotByte s m i 0).toNat,
   byteList m (slotAddress s i + BitVec.ofNat 64 valueOffset) (slotByte s m i 1).toNat⟩

def entries (s : Cpu) (m : Mem) (n : Nat) : List Discv5.EntrySet.Entry :=
  (List.range n).map (readSlot s m)

def oldEntries (s : Cpu) := entries s s.mem (count s)
def input (s : Cpu) : Discv5.EntrySet.Entry :=
  ⟨byteList s.mem (keyLoan s).base (keyLoan s).size,
   byteList s.mem (valueLoan s).base (valueLoan s).size⟩

def readRegions (s : Cpu) := [stack s, returnSlot s, table s, keyLoan s, valueLoan s]
def writeRegions (s : Cpu) := [stack s, table s]
def codeRegions (s : Cpu) := [callerCode s, copyCode s]

/-- The native caller and both key/value loans use ordinary, stable memory.
The stack grants cover the 72-byte frame, its deepest native copy return
address, and read-only access to the original return word. -/
structure Entry (loan : Grants) (s : Cpu) : Prop where
  live : s.ms = none
  callerImage : ImageLoaded s.rip s.mem
  copyImage : Discv5.Copy.X86_64.ImageLoaded (copyTarget s.rip) s.mem
  below : 5232 ≤ s.rip.toNat
  stackLower : 80 ≤ s.regs.rsp.toNat
  stackUpper : s.regs.rsp.toNat + 8 ≤ 2^64
  stackAligned : s.regs.rsp.toNat % 16 = 8
  directionClear : s.flags.df = false
  stateValid : (stateAddress s).toNat + entriesOffset + capacity*slotSize ≤ 2^64
  keys : 0 < keyLength s ∧ keyLength s ≤ keyCapacity
  values : valueLength s ≤ valueCapacity
  countBound : count s ≤ capacity
  validSlots : ∀ slot ∈ oldEntries s, slot.Valid
  ordered : (oldEntries s).Pairwise (fun a b => EthLib.Networking.Enr.keyLt a.enrPair.1 b.enrPair.1)
  textValid : ∀ r ∈ codeRegions s, r.Valid
  textSeparate : (callerCode s).Disjoint (copyCode s)
  readValid : ∀ r ∈ readRegions s, r.Valid
  readGranted : ∀ r ∈ readRegions s, ∀ a, r.Contains a → loan.readable a
  readCanonical : ∀ r ∈ readRegions s, ∀ a, r.Contains a → canonical a = true
  writeGranted : ∀ r ∈ writeRegions s, ∀ a, r.Contains a → loan.writable a
  textGranted : ∀ r ∈ codeRegions s, ∀ a, r.Contains a → loan.executable a ∧ canonical a = true
  stackApart : ∀ r ∈ [returnSlot s, table s, keyLoan s, valueLoan s, callerCode s, copyCode s], (stack s).Disjoint r
  tableApart : ∀ r ∈ [returnSlot s, keyLoan s, valueLoan s, callerCode s, copyCode s], (table s).Disjoint r
  returnOutside : ∀ r ∈ codeRegions s, ¬r.Contains (continuation s)
  returnExecutable : loan.executable (continuation s)
  returnCanonical : canonical (continuation s) = true

inductive Event where
  | caller (access : Access)
  | copy (access : Discv5.Copy.X86_64.Observation)

def CopySite (i : Site) : Prop := i = 50 ∨ i = 64 ∨ i = 69

inductive Replay (base stop : Address) : Cpu → List Event → Cpu → Prop where
  | done (s : Cpu) : Replay base stop s [] s
  | next {s t : Cpu} {tail : List Event} (i : Site)
      (live : s.ms = none) (inside : s.rip ≠ stop) (pc : s.rip = sitePC base i)
      (fetched : fetch base s = some (instructionAt i))
      (rest : Replay base stop (step (instructionAt i) s) tail t) :
      Replay base stop s (.caller (observe s (instructionAt i)) :: tail) t
  | copy {s u t : Cpu} {tail : List Event} {copied : List Discv5.Copy.X86_64.Observation}
      (i : Site) (site : CopySite i) (pc : s.rip = copyTarget base)
      (link : Discv5.Copy.X86_64.continuation s = sitePC base i + 5#64)
      (native : Discv5.Copy.X86_64.Completed s u copied)
      (rest : Replay base stop u tail t) :
      Replay base stop s (copied.map Event.copy ++ tail) t

def Completed (s t : Cpu) (trace : List Event) : Prop :=
  Replay s.rip (continuation s) s trace t ∧ t.rip = continuation s ∧ t.ms = none

end Discv5.EntrySet.X86_64
