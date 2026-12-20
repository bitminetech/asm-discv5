import ImportedProofs.Secp256k1Sign.RecordChangePayloadRISCV64

namespace Discv5.RecordChange.RISCV64.EntryAccess

open LeanRV64D Discv5.Baseline
open Discv5.RecordBuild (Input)
open Discv5.EntrySet.RISCV64
open Discv5.LogDistance.RISCV64 (Machine link)
open Discv5.Bucket.RISCV64 (Placement savedGpr)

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

noncomputable def layout (s : Machine) (base : Address) : Layout :=
  ⟨base, stackPointer s, stateAddress s, link s,
    (keyLoan s).base, (keyLoan s).size, (valueLoan s).base, (valueLoan s).size⟩

namespace Layout

def stack (l : Layout) : Region := ⟨l.sp - 112#64,112⟩

def table (l : Layout) : Region := ⟨l.root + 496,1544⟩

def keyLoan (l : Layout) : Region := ⟨l.key,l.keySize⟩

def valueLoan (l : Layout) : Region := ⟨l.value,l.valueSize⟩

def readRegions (l : Layout) : List Region := [l.stack,l.table,l.keyLoan,l.valueLoan]

def writeRegions (l : Layout) : List Region := [l.stack,l.table]

end Layout

structure Grant (p : Placement) (s : Machine) (l : Layout) : Prop where
  loaded : Loaded p s l.ip Discv5.EntrySet.RISCV64.image
  copyLoaded : Loaded p s (copyPC l.ip) Discv5.Copy.Image.riscv64
  textValid : ∀ r ∈ text l.ip, r.Valid
  textDisjoint : (callerCode l.ip).Disjoint (copyCode l.ip)
  alignment : l.ip.toNat % 2 = 0
  calleeBelow : 4464 ≤ l.ip.toNat
  copyAlignment : (copyPC l.ip).toNat % 4 = 0
  stackBelow : 112 ≤ (l.sp).toNat
  stackAligned : (l.sp).toNat % 16 = 0
  stateValid : (l.root).toNat + EntrySet.entriesOffset + EntrySet.capacity*EntrySet.slotSize ≤ 2^64
  stateAligned : (l.root).toNat % 8 = 0
  readValid : ∀ r ∈ l.readRegions, r.Valid
  stackApart : ∀ r ∈ [l.table,l.keyLoan,l.valueLoan,callerCode l.ip,copyCode l.ip], (l.stack).Disjoint r
  tableApart : ∀ r ∈ [l.keyLoan,l.valueLoan,callerCode l.ip,copyCode l.ip], (l.table).Disjoint r
  linkAligned : (l.back).toNat % 2 = 0
  linkExecutable : p.executable (l.back)
  linkOutside : ¬Text l.ip (l.back)

variable {s : Machine} {p : Placement} {base : Address} {m : Arm64.Memory} {x : Input} {sk : Vector UInt8 32}

theorem establish (g : Grant p s (layout s base))
    (h : Incoming m x sk p s)
    (valid : (input p s).Valid)
    (ip : s.regs.get? .PC = some base)
    (rootReg : s.regs.get? .x10 = some (stateAddress s))
    (keyPtr : s.regs.get? .x11 = some (keyLoan s).base)
    (keyLen : s.regs.get? .x12 = some (BitVec.ofNat 64 (keyLoan s).size))
    (valuePtr : s.regs.get? .x13 = some (valueLoan s).base)
    (valueLen : s.regs.get? .x14 = some (BitVec.ofNat 64 (valueLoan s).size))
    (stackReg : s.regs.get? .x2 = some (stackPointer s))
    (saved : ∀ i < 13, ∃ value, savedGpr s i = some value)
    (linkReg : s.regs.get? .x1 = some (link s))
    (platform : Boundary p s base) :
    Entry p s base := by
  obtain ⟨countOk,slots,sorted⟩ := h.valid
  have sizes : (input p s).key.length = (keyLoan s).size ∧ (input p s).value.length = (valueLoan s).size := by
    simp [input,EntrySet.RISCV64.bytes]
  unfold EntrySet.Entry.Valid at valid
  rw [sizes.1,sizes.2] at valid
  have keys := And.intro valid.1 valid.2.1
  have values := valid.2.2
  exact ⟨ip,g.loaded,g.copyLoaded,g.textValid,g.textDisjoint,
    g.alignment,g.calleeBelow,g.copyAlignment,rootReg,keyPtr,
    keyLen,valuePtr,valueLen,stackReg,g.stackBelow,
    g.stackAligned,g.stateValid,g.stateAligned,keys,values,
    countOk,slots,sorted,g.readValid,g.stackApart,
    g.tableApart,saved,linkReg,g.linkAligned,g.linkExecutable,
    g.linkOutside,platform⟩

end Discv5.RecordChange.RISCV64.EntryAccess
