import Models.Discv5LocalRecordX86_64

namespace Discv5.LocalRecord.X86_64

open X86 Discv5.Baseline
open Discv5.Reference.ResultRecord (localLengthOffset localRecordOffset)
open EthLib.Networking.Enr

abbrev Grants := Discv5.Copy.X86_64.Grants

def callerCode (s : Cpu) : Region := ⟨s.rip, 95⟩
def copyCode (s : Cpu) : Region := ⟨copyPC s.rip, 9⟩
def stack (s : Cpu) : Region := ⟨s.regs.rsp - 64#64, 64⟩
def returnSlot (s : Cpu) : Region := ⟨s.regs.rsp, 8⟩
def continuation (s : Cpu) : Address := s.mem.readSize .q s.regs.rsp
def stateRoot (s : Cpu) : Address := s.regs.rdi
def bufferRoot (s : Cpu) : Address := s.regs.rsi
def lengthField (s : Cpu) : Address := stateRoot s + localLengthOffset
def bytesField (s : Cpu) : Address := stateRoot s + localRecordOffset
def originSize (s : Cpu) : Nat := (s.mem.readSize .q (lengthField s)).toNat
def bufferSize (s : Cpu) : Nat := (s.mem.readSize .q (bufferRoot s)).toNat
def origin (s : Cpu) : Region := ⟨bytesField s, originSize s⟩
def lengthLoan (s : Cpu) : Region := ⟨lengthField s, 8⟩
def sizeLoan (s : Cpu) : Region := ⟨bufferRoot s, 8⟩
def bufferLoan (s : Cpu) : Region := ⟨bufferRoot s, bufferSize s⟩
def outputHeader (s : Cpu) : Region := ⟨bufferRoot s + 8#64, 16⟩
def payload (s : Cpu) : Region := ⟨bufferRoot s + 24#64, originSize s⟩
def sourceBytes (s : Cpu) : List (BitVec 8) :=
  Discv5.Copy.X86_64.readBytes s.mem (origin s).base (origin s).size

abbrev Fits (s : Cpu) : Prop := headerSize + originSize s ≤ bufferSize s

def textRegions (s : Cpu) : List Region := [callerCode s, copyCode s]
def sources (s : Cpu) : List Region := [returnSlot s, origin s, lengthLoan s, sizeLoan s]
def immutable (s : Cpu) : List Region := textRegions s ++ [returnSlot s, origin s, lengthLoan s]

structure Entry (g : Grants) (s : Cpu) : Prop where
  running : s.ms = none
  forward : s.flags.df = false
  callerLoaded : ImageLoaded s.rip s.mem
  copyLoaded : Discv5.Copy.X86_64.ImageLoaded (copyPC s.rip) s.mem
  codeValid : ∀ r ∈ textRegions s, r.Valid
  codeBelow : 2528 ≤ s.rip.toNat
  stackLower : 64 ≤ s.regs.rsp.toNat
  stackAligned : s.regs.rsp.toNat % 16 = 8
  resumedSPCanonical : canonical (s.regs.rsp + 8#64) = true
  returnCanonical : canonical (continuation s) = true
  retExecutable : g.executable (continuation s)
  retOutside : ∀ r ∈ stack s :: bufferLoan s :: textRegions s, ¬r.Contains (continuation s)
  inputValid : ∀ r ∈ sources s, r.Valid
  inputGrant : ∀ r ∈ sources s, ∀ a, r.Contains a → g.readable a ∧ canonical a = true
  codeGrant : ∀ r ∈ textRegions s, ∀ a, r.Contains a → g.executable a ∧ canonical a = true
  stackGrant : ∀ a, (stack s).Contains a → g.readable a ∧ g.writable a ∧ canonical a = true
  bufferValid : (bufferLoan s).Valid
  bufferGrant : ∀ a, (bufferLoan s).Contains a → g.writable a ∧ canonical a = true
  bufferAligned : (bufferRoot s).toNat % 8 = 0
  countFits : originSize s ≤ recordCapacity
  stackApart : ∀ r ∈ bufferLoan s :: (sources s ++ textRegions s), r.Disjoint (stack s)
  bufferApart : ∀ r ∈ immutable s, r.Disjoint (bufferLoan s)

def Encodes (s : Cpu) (record : Enr) : Prop :=
  ∃ bytes, record.encode = .ok bytes ∧ sourceBytes s = bytes.data.toList.map UInt8.toBitVec

theorem source_eq_ethlib {s : Cpu} {record : Enr} (encoded : Encodes s record) :
    copyRecord (bufferSize s) (sourceBytes s) = ethlibRecord (bufferSize s) record := by
  obtain ⟨bytes, wire, source⟩ := encoded
  rw [source]
  exact copy_eq_ethlib (bufferSize s) record bytes wire

end Discv5.LocalRecord.X86_64
