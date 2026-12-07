import Models.Discv5LocalRecordARM64
import Requirements.Discv5CopyARM64

namespace Discv5.LocalRecord.ARM64

open Arm64 Discv5.Baseline
open Discv5.Reference.ResultRecord (localLengthOffset localRecordOffset)
open EthLib.Networking.Enr

def callerCode (s : State) : Region := ⟨s.pc, 124⟩
def copyCode (s : State) : Region := ⟨copyPC s.pc, 48⟩
def stack (s : State) : Region := ⟨s.sp - 96#64, 96⟩
def retPC (s : State) : Address := s.readReg64 .lr
def stateRoot (s : State) : Address := s.readReg64 .x0
def bufferRoot (s : State) : Address := s.readReg64 .x1
def lengthField (s : State) : Address := stateRoot s + localLengthOffset
def bytesField (s : State) : Address := stateRoot s + localRecordOffset
def originSize (s : State) : Nat := (s.mem.read64 (lengthField s)).toNat
def bufferSize (s : State) : Nat := (s.mem.read64 (bufferRoot s)).toNat
def origin (s : State) : Region := ⟨bytesField s, originSize s⟩
def lengthLoan (s : State) : Region := ⟨lengthField s, 8⟩
def sizeLoan (s : State) : Region := ⟨bufferRoot s, 8⟩
def bufferLoan (s : State) : Region := ⟨bufferRoot s, bufferSize s⟩
def payload (s : State) : Region := ⟨bufferRoot s + 24#64, originSize s⟩
def outputHeader (s : State) : Region := ⟨bufferRoot s + 8#64, 16⟩
def sourceBytes (s : State) : List (BitVec 8) := Discv5.Copy.ARM64.readBytes s.mem (origin s).base (origin s).size
abbrev Fits (s : State) : Prop := headerSize + originSize s ≤ bufferSize s

def inputs (s : State) : List Region := [callerCode s, copyCode s, origin s, lengthLoan s, sizeLoan s]
def Protected (s : State) (a : Address) : Prop := (∃ r ∈ inputs s, r.Contains a) ∨ (stack s).Contains a ∨ (bufferLoan s).Contains a

structure Entry (s : State) : Prop where
  running : s.status = .Running
  callerLoaded : ImageLoaded s.pc s.mem
  copyLoaded : Discv5.Copy.ARM64.ImageLoaded (copyPC s.pc) s.mem
  callerValid : (callerCode s).Valid
  copyValid : (copyCode s).Valid
  codeBelow : 2656 ≤ s.pc.toNat
  stackLower : 96 ≤ s.sp.toNat
  stackAligned : s.sp.toNat % 16 = 0
  stackRead : s.mem.canRead (stack s).base 96 = true
  stackWrite : s.mem.canWrite (stack s).base 96 = true
  countFits : originSize s ≤ recordCapacity
  originValid : (origin s).Valid
  originRead : s.mem.canRead (origin s).base (origin s).size = true
  lengthValid : (lengthLoan s).Valid
  lengthRead : s.mem.canRead (lengthField s) 8 = true
  sizeValid : (sizeLoan s).Valid
  sizeRead : s.mem.canRead (bufferRoot s) 8 = true
  bufferAligned : (bufferRoot s).toNat % 8 = 0
  bufferValid : (bufferLoan s).Valid
  bufferWrite : s.mem.canWrite (bufferLoan s).base (bufferLoan s).size = true
  stackApart : ∀ r ∈ bufferLoan s :: inputs s, r.Disjoint (stack s)
  bufferApart : ∀ r ∈ [callerCode s, copyCode s, origin s, lengthLoan s], r.Disjoint (bufferLoan s)
  retAligned : (retPC s).toNat % 4 = 0
  retExec : s.mem.canExec (retPC s) 4 = true
  retOutside : ¬(callerCode s).Contains (retPC s) ∧ ¬(copyCode s).Contains (retPC s)
  retPreserved : ∀ i < 4, ¬(stack s).Contains (retPC s + BitVec.ofNat 64 i) ∧
    ¬(bufferLoan s).Contains (retPC s + BitVec.ofNat 64 i)

def Encodes (s : State) (record : Enr) : Prop :=
  ∃ bytes, record.encode = .ok bytes ∧ sourceBytes s = bytes.data.toList.map UInt8.toBitVec

theorem source_eq_ethlib {s : State} {record : Enr} (encoded : Encodes s record) :
    copyRecord (bufferSize s) (sourceBytes s) = ethlibRecord (bufferSize s) record := by
  obtain ⟨bytes, wire, source⟩ := encoded
  rw [source]
  exact copy_eq_ethlib (bufferSize s) record bytes wire

end Discv5.LocalRecord.ARM64
