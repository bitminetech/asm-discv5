import ImportedProofs.Discv5ChallengeNew.RISCV64.Lookup
import ImportedProofs.Discv5ChallengeNew.RISCV64.Store
import Models.Discv5ChallengeNewImage

namespace Discv5.ChallengeNew.RISCV64

open LeanRV64D Crypto.RISCV64 Crypto.RISCV64.SailPort
open Discv5.Baseline (Region)
open Discv5.Hash.RISCV64 (LinkedImage)
open Discv5.Reseed.RISCV64 (TranslatedMemory VirtualState PeerPlatform SamePermission)
open Discv5.Bucket.RISCV64 (Placement)
open Discv5.NodeFind (slotCount slotSize)

def wholeStack (s : CPU) : Region := ⟨s.reg 2 - 800#64, 800⟩
def saveStack (s : CPU) : Region := ⟨frame s, 112⟩
def slot (s : CPU) : Region := ⟨s.reg 11, 136⟩
def touchedSlot (s : CPU) : Region := ⟨s.reg 11, 135⟩
def counter (s : CPU) : Region := ⟨cpuRoot s + 144#64, 8⟩
def randomKey (s : CPU) : Region := ⟨cpuRoot s + 112#64, 32⟩
def rootLoan (s : CPU) : Region := ⟨s.reg 10 + 8#64, 8⟩
def clockLoan (s : CPU) : Region := ⟨s.reg 10 + 24#64, 8⟩
def endpointLoan (s : CPU) : Region := ⟨s.reg 10 + 32#64, 32⟩
def nonceLoan (s : CPU) : Region := ⟨s.reg 10 + 152#64, 12⟩
def senderLoan (s : CPU) : Region := ⟨s.reg 10 + 176#64, 32⟩
def nodeTable (s : CPU) : Region := ⟨cpuTable s, slotCount * slotSize⟩
def protocolLoan (linked : LinkedImage) : Region := ⟨protocolAddress (wrappedAddress linked), 6⟩

def dataLoans (linked : LinkedImage) (s : CPU) : List Region :=
  [rootLoan s, clockLoan s, endpointLoan s, nonceLoan s, senderLoan s,
    randomKey s, nodeTable s, protocolLoan linked]

def codeLoans (linked : LinkedImage) : List Region :=
  let base := wrappedAddress linked
  [⟨base, 220⟩, Discv5.Copy.RISCV64.codeRegion (copyBase base),
    ⟨randomBase base, 156⟩, ⟨Discv5.Random.RISCV64.shaAddress linked, Crypto.RISCV64.image.size⟩,
    Discv5.NodeFind.RISCV64.callerCode (nodeFindBase base),
    Discv5.NodeFind.RISCV64.calleeCode (nodeFindBase base),
    Discv5.StoreBE.RISCV64.codeRegion (storeBase base)]

def InLoans (loans : List Region) (a : Addr) : Prop := ∃ span ∈ loans, span.Contains a

def readLoans (linked : LinkedImage) (s : CPU) : List Region :=
  dataLoans linked s ++ codeLoans linked ++ [⟨s.reg 1, 1⟩]

def writeLoans (s : CPU) : List Region := [wholeStack s, slot s, counter s]

def protectedAddress (linked : LinkedImage) (s : CPU) (a : Addr) : Prop :=
  InLoans (readLoans linked s ++ writeLoans s) a

/-- The native placement and read/write leases persist as the wrapper and its
callees retire. Read-only inputs may alias one another. Written spans have
exclusive backing, including against aliases of executable bytes. -/
structure Entry (layout : TranslatedMemory) (ordinary : Addr → Prop) (p : Placement)
    (linked : LinkedImage) (s : CPU) (m : RegisterMachine) : Prop where
  native : VirtualState layout m s
  authority : PeerPlatform layout ordinary m s
  mapping : ∀ a, p.physical a = layout.backing a
  pc : s.pc = wrappedAddress linked
  loaded : WrapperLoaded (wrappedAddress linked) s.mem
  executable : s.mem.canExec (wrappedAddress linked) 220 = true
  stackDepth : 800 ≤ (s.reg 2).toNat
  stackAligned : (s.reg 2).toNat % 16 = 0
  scratchFits : (s.reg 10).toNat + 64760 ≤ 2^64
  stateFits : (cpuRoot s).toNat + 2096 + slotCount * slotSize ≤ 2^64
  tableNonzero : cpuTable s ≠ 0#64
  inputFits : ∀ span ∈ dataLoans linked s, span.Valid
  slotFits : (slot s).Valid
  counterFits : (counter s).Valid
  separated : ∀ a, InLoans (writeLoans s) a → ¬InLoans (readLoans linked s) a
  writesSeparate : (writeLoans s).Pairwise Region.Disjoint
  returnOutside : ¬InLoans (codeLoans linked) (s.reg 1)
  returnEven : (s.reg 1).toNat % 2 = 0
  observes : ∀ a, protectedAddress linked s a → layout.observed a
  owned : ∀ a, InLoans (writeLoans s) a → layout.owned (layout.backing a)
  ownedOnly : ∀ phys, layout.owned phys → ∃ a, InLoans (writeLoans s) a ∧ layout.backing a = phys
  unique : ∀ a, InLoans (writeLoans s) a → ∀ b, layout.observed b →
    layout.backing b = layout.backing a → b = a
  canRead : ∀ a, InLoans (readLoans linked s ++ [wholeStack s, counter s]) a →
    s.mem.canRead a 1 = true
  canWrite : ∀ a, InLoans (writeLoans s) a → s.mem.canWrite a 1 = true
  constant : ∀ i : Fin 6,
    s.mem.read8 (protocolAddress (wrappedAddress linked) + BitVec.ofNat 64 i.val) = Image.protocol[i.val]!

theorem code_geometry (linked : LinkedImage) :
    (wrappedAddress linked).toNat + 220 ≤ 2^64 ∧ (wrappedAddress linked).toNat % 4 = 0 := by
  cases linked <;> decide +kernel

end Discv5.ChallengeNew.RISCV64
