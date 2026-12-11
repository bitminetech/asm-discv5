import ImportedProofs.Discv5ChallengeNew.ARM64.Code
import Equal.Discv5CopyARM64
import Equal.Discv5NodeFindARM64
import Equal.Discv5RandomARM64
import Equal.Discv5StoreBEARM64

namespace Discv5.ChallengeNew.ARM64

open Arm64 Crypto.ARM64.Imported
open Crypto.Baseline (BorrowScope Region)


def tableLoan (s : State) : Region := ⟨tableAddress s, NodeFind.slotCount * NodeFind.slotSize⟩
def frameLoan (s : State) : Region := ⟨s.sp - 96#64, 96⟩
def stackBytes (s : State) : Region := ⟨s.sp - 704#64, 704⟩
def slotLoan (s : State) : Region := ⟨challenge s, 136⟩
def writtenSlot (s : State) : Region := ⟨challenge s, 135⟩
def counterBytes (s : State) : Region := ⟨counterAddress s, 8⟩
def keyBytes (s : State) : Region := ⟨keyAddress s, 32⟩
def rootBytes (s : State) : Region := ⟨rootAddress s, 8⟩
def clockBytes (s : State) : Region := ⟨clockAddress s, 8⟩
def endpointBytes (s : State) : Region := ⟨endpointAddress s, 32⟩
def nonceBytes (s : State) : Region := ⟨nonceAddress s, 12⟩
def senderBytes (s : State) : Region := ⟨senderAddress s, 32⟩
def protocolBytes (pc : Word) : Region := ⟨protocolAddress pc, 6⟩

def dataRegions (s : State) : List Region :=
  [rootBytes s, clockBytes s, endpointBytes s, nonceBytes s, senderBytes s,
   keyBytes s, tableLoan s, protocolBytes s.pc]

def codeRegions (s : State) (sha : Word) : List Region :=
  [⟨s.pc, 252⟩, ⟨copyBase s.pc, 48⟩, ⟨randomBase s.pc, 184⟩,
    ⟨nodeFindBase s.pc, 128⟩, ⟨NodeFind.ARM64.target (nodeFindBase s.pc), 44⟩,
    ⟨storeBase s.pc, 28⟩, callerImage sha]

def InRegions (regions : List Region) (p : Word) : Prop :=
  ∃ r ∈ regions, r.Contains p

def scope (s : State) (sha : Word) : BorrowScope where
  shared p := InRegions (dataRegions s ++ codeRegions s sha ++ [⟨s.readReg64 .lr, 4⟩]) p
  exclusive p := InRegions [stackBytes s, slotLoan s, counterBytes s] p

def Written (s : State) (p : Word) : Prop :=
  InRegions [stackBytes s, writtenSlot s, counterBytes s] p

/-- The loader supplies exact executable images and the six protocol bytes.
The caller lends the accessed parts of scratch and state, exclusive output,
and ordinary stack RAM including the deepest Random subcall. -/
structure Entry (s : State) (sha : Word) (calls : Random.ARM64.BranchWords) : Prop where
  live : s.status = .Running
  coreBase : 0x26a0 ≤ s.pc.toNat
  frameAvailable : 704 ≤ s.sp.toNat
  stackAligned : s.sp.toNat % 16 = 0
  rootAligned : (root s).toNat % 8 = 0
  slotAligned : (challenge s).toNat % 8 = 0
  scratchAligned : (scratch s).toNat % 8 = 0
  scratchExtent : (scratch s).toNat + 64760 ≤ 2^64
  stateExtent : (root s).toNat + 2096 + NodeFind.slotCount * NodeFind.slotSize ≤ 2^64
  tableNonzero : tableAddress s ≠ 0#64
  readValid : ∀ r ∈ dataRegions s, r.Valid
  codeValid : ∀ r ∈ codeRegions s sha, r.Valid
  slotValid : (slotLoan s).Valid
  counterValid : (counterBytes s).Valid
  separated : ∀ p, (scope s sha).exclusive p → ¬ (scope s sha).shared p
  stackSlot : (stackBytes s).Disjoint (slotLoan s)
  stackCounter : (stackBytes s).Disjoint (counterBytes s)
  slotCounter : (slotLoan s).Disjoint (counterBytes s)
  codeSeparate : (codeRegions s sha).Pairwise Region.Disjoint
  linkOutside : ¬InRegions (codeRegions s sha) (s.readReg64 .lr)
  linkAligned : (s.readReg64 .lr).toNat % 4 = 0
  linkExecutable : s.mem.canExec (s.readReg64 .lr) 4 = true
  reads : ∀ p, InRegions (dataRegions s ++ [stackBytes s, counterBytes s]) p →
    s.mem.canRead p 1 = true
  writes : ∀ p, (scope s sha).exclusive p → s.mem.canWrite p 1 = true
  wrapper : (program s.pc).CodeLoaded s.mem
  copy : Copy.ARM64.ImageLoaded (copyBase s.pc) s.mem
  random : (Random.ARM64.program (randomBase s.pc) calls).CodeLoaded s.mem
  shaLoaded : (Crypto.ARM64.Imported.program sha).CodeLoaded s.mem
  nodeFind : NodeFind.ARM64.ImageLoaded (nodeFindBase s.pc) s.mem
  compare : Discv5.Model.ByteEqual.ARM64.ImageLoaded (NodeFind.ARM64.target (nodeFindBase s.pc)) s.mem
  store : StoreBE.ARM64.HasImage (storeBase s.pc) s.mem
  relocations : Random.ARM64.Relocations (randomBase s.pc) sha (copyBase s.pc) calls
  constant : ∀ i : Fin 6, s.mem.read8 (protocolAddress s.pc + BitVec.ofNat 64 i.val) =
    Image.protocol[i.val]!

end Discv5.ChallengeNew.ARM64
