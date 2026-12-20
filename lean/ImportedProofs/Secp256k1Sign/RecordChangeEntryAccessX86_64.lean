import ImportedProofs.Secp256k1Sign.RecordChangePayloadX86_64

namespace Discv5.RecordChange.X86_64.EntryAccess

open X86 Discv5.Baseline
open Discv5.RecordBuild (Input)
open Discv5.EntrySet.X86_64

set_option maxHeartbeats 3000000
set_option maxRecDepth 32000

structure Layout where
  ip : Address
  sp : Address
  root : Address
  back : Address
  key : Address
  keySize : Nat
  value : Address
  valueSize : Nat

def layout (s : Cpu) : Layout :=
  ⟨s.rip, s.regs.rsp, stateAddress s, continuation s,
    (keyLoan s).base, (keyLoan s).size, (valueLoan s).base, (valueLoan s).size⟩

namespace Layout

def stack (l : Layout) : Region := ⟨l.sp - 80#64,80⟩

def table (l : Layout) : Region := ⟨l.root + 496,1544⟩

def returnSlot (l : Layout) : Region := ⟨l.sp,8⟩

def keyLoan (l : Layout) : Region := ⟨l.key,l.keySize⟩

def valueLoan (l : Layout) : Region := ⟨l.value,l.valueSize⟩

def callerCode (l : Layout) : Region := ⟨l.ip, Discv5.EntrySet.Image.x86_64.length⟩

def copyCode (l : Layout) : Region := ⟨copyTarget l.ip, Discv5.Copy.Image.x86_64.length⟩

def readRegions (l : Layout) : List Region := [l.stack, l.returnSlot, l.table, l.keyLoan, l.valueLoan]

def writeRegions (l : Layout) : List Region := [l.stack, l.table]

def codeRegions (l : Layout) : List Region := [l.callerCode, l.copyCode]

end Layout

structure Grant (loan : Grants) (memory : Mem) (l : Layout) : Prop where
  callerImage : ImageLoaded l.ip memory
  copyImage : Discv5.Copy.X86_64.ImageLoaded (copyTarget l.ip) memory
  below : 5232 ≤ l.ip.toNat
  stackLower : 80 ≤ l.sp.toNat
  stackUpper : l.sp.toNat + 8 ≤ 2^64
  stackAligned : l.sp.toNat % 16 = 8
  stateValid : (l.root).toNat + EntrySet.entriesOffset + EntrySet.capacity*EntrySet.slotSize ≤ 2^64
  textValid : ∀ r ∈ l.codeRegions, r.Valid
  textSeparate : (l.callerCode).Disjoint (l.copyCode)
  readValid : ∀ r ∈ l.readRegions, r.Valid
  readGranted : ∀ r ∈ l.readRegions, ∀ a, r.Contains a → loan.readable a
  readCanonical : ∀ r ∈ l.readRegions, ∀ a, r.Contains a → canonical a = true
  writeGranted : ∀ r ∈ l.writeRegions, ∀ a, r.Contains a → loan.writable a
  textGranted : ∀ r ∈ l.codeRegions, ∀ a, r.Contains a → loan.executable a ∧ canonical a = true
  stackApart : ∀ r ∈ [l.returnSlot, l.table, l.keyLoan, l.valueLoan, l.callerCode, l.copyCode], (l.stack).Disjoint r
  tableApart : ∀ r ∈ [l.returnSlot, l.keyLoan, l.valueLoan, l.callerCode, l.copyCode], (l.table).Disjoint r
  returnOutside : ∀ r ∈ l.codeRegions, ¬r.Contains (l.back)
  returnExecutable : loan.executable (l.back)
  returnCanonical : canonical (l.back) = true

variable {s : Cpu} {loan : Grants} {m : Arm64.Memory} {x : Input} {sk : Vector UInt8 32}

theorem establish (g : Grant loan s.mem (layout s))
    (h : Incoming m x sk s)
    (valid : (input s).Valid)
    (live : s.ms = none)
    (forward : s.flags.df = false) :
    Entry loan s := by
  obtain ⟨countOk,slots,sorted⟩ := h.valid
  have sizes : (input s).key.length = keyLength s ∧ (input s).value.length = valueLength s := by
    simp [input,byteList,keyLoan,valueLoan]
  unfold EntrySet.Entry.Valid at valid
  rw [sizes.1,sizes.2] at valid
  have keys := And.intro valid.1 valid.2.1
  have values := valid.2.2
  exact ⟨live,g.callerImage,g.copyImage,g.below,g.stackLower,
    g.stackUpper,g.stackAligned,forward,g.stateValid,keys,
    values,countOk,slots,sorted,g.textValid,
    g.textSeparate,g.readValid,g.readGranted,g.readCanonical,g.writeGranted,
    g.textGranted,g.stackApart,g.tableApart,g.returnOutside,g.returnExecutable,
    g.returnCanonical⟩

end Discv5.RecordChange.X86_64.EntryAccess
