import ImportedProofs.Secp256k1Sign.RecordChangePayloadARM64

namespace Discv5.RecordChange.ARM64.EntryAccess

open Arm64 Discv5.Baseline
open Discv5.RecordBuild (Input)
open Discv5.EntrySet.ARM64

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

def layout (s : State) : Layout :=
  ⟨s.pc, s.sp, stateAddress s, continuation s,
    (keyLoan s).base, (keyLoan s).size, (valueLoan s).base, (valueLoan s).size⟩

namespace Layout

def stack (l : Layout) : Region := ⟨l.sp - 96#64,96⟩

def table (l : Layout) : Region := ⟨l.root + 496,1544⟩

def keyLoan (l : Layout) : Region := ⟨l.key,l.keySize⟩

def valueLoan (l : Layout) : Region := ⟨l.value,l.valueSize⟩

def code (l : Layout) : Region := ⟨l.ip, 324⟩

def copyCode (l : Layout) : Region := ⟨copyPC l.ip, 48⟩

def readRegions (l : Layout) : List Region := [l.stack, l.table, l.keyLoan, l.valueLoan]

def writeRegions (l : Layout) : List Region := [l.stack, l.table]

def textRegions (l : Layout) : List Region := [l.code, l.copyCode]

end Layout

structure Grant (memory : Memory) (l : Layout) : Prop where
  callerImage : ImageLoaded l.ip memory
  copyImage : Discv5.Copy.ARM64.ImageLoaded (copyPC l.ip) memory
  below : 5104 ≤ l.ip.toNat
  codeValid : ∀ r ∈ l.textRegions, r.Valid
  codeDisjoint : (l.code).Disjoint (l.copyCode)
  spAligned : l.sp.toNat % 16 = 0
  stackLower : 96 ≤ l.sp.toNat
  stateValid : (l.root).toNat + EntrySet.entriesOffset + EntrySet.capacity * EntrySet.slotSize ≤ 2 ^ 64
  stateAligned : (l.root).toNat % 8 = 0
  readValid : ∀ r ∈ l.readRegions, r.Valid
  readGrant : ∀ r ∈ l.readRegions, memory.canRead r.base r.size = true
  writeGrant : ∀ r ∈ l.writeRegions, memory.canWrite r.base r.size = true
  stackApart : ∀ r ∈ [l.table, l.keyLoan, l.valueLoan, l.code, l.copyCode], (l.stack).Disjoint r
  tableApart : ∀ r ∈ [l.keyLoan, l.valueLoan, l.code, l.copyCode], (l.table).Disjoint r
  returnAligned : (l.back).toNat % 4 = 0
  returnExec : memory.canExec (l.back) 4 = true
  returnOutside : ∀ r ∈ l.textRegions, ¬ r.Contains (l.back)
  returnPreserved : ∀ r ∈ l.writeRegions, ∀ i < 4, ¬ r.Contains (l.back + BitVec.ofNat 64 i)

variable {s : State} {m : Arm64.Memory} {x : Input} {sk : Vector UInt8 32}

theorem establish (g : Grant s.mem (layout s))
    (h : Incoming m x sk s)
    (valid : (input s).Valid)
    (live : s.status = .Running) :
    Entry s := by
  obtain ⟨countOk,slots,sorted⟩ := h.valid
  have sizes : (input s).key.length = keyLength s ∧ (input s).value.length = valueLength s := by
    simp only [input,readBytes,List.length_map,keyLoan,valueLoan]
    exact ⟨Discv5.Copy.ARM64.readBytes_length _ _ _,Discv5.Copy.ARM64.readBytes_length _ _ _⟩
  unfold EntrySet.Entry.Valid at valid
  rw [sizes.1,sizes.2] at valid
  have keys := And.intro valid.1 valid.2.1
  have values := valid.2.2
  exact ⟨live,g.callerImage,g.copyImage,g.below,g.codeValid,
    g.codeDisjoint,g.spAligned,g.stackLower,g.stateValid,g.stateAligned,
    keys,values,countOk,slots,sorted,
    g.readValid,g.readGrant,g.writeGrant,g.stackApart,g.tableApart,
    g.returnAligned,g.returnExec,g.returnOutside,g.returnPreserved⟩

end Discv5.RecordChange.ARM64.EntryAccess
