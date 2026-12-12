import ImportedProofs.Discv5ChallengeNew.X86_64.Input
import Models.Discv5ChallengeNewImage
import ImportedProofs.Discv5RandomX86_64.Entry
import Requirements.Discv5CopyX86_64
import Requirements.Discv5NodeFindX86_64
import Requirements.Discv5StoreBEX86_64

namespace Discv5.ChallengeNew.X86_64

open X86 Crypto.Baseline

def tableLoan (s : Cpu) : Region := ⟨tableAddress s, NodeFind.slotCount * NodeFind.slotSize⟩
def stackBytes (s : Cpu) : Region := ⟨s.regs.rsp - 728#64, 728⟩
def frameBytes (s : Cpu) : Region := ⟨s.regs.rsp - 56#64, 56⟩
def returnBytes (s : Cpu) : Region := ⟨s.regs.rsp, 8⟩
def continuation (s : Cpu) : Val := s.mem.readSize .q s.regs.rsp
def slotLoan (s : Cpu) : Region := ⟨challenge s, 136⟩
def writtenSlot (s : Cpu) : Region := ⟨challenge s, 135⟩
def counterBytes (s : Cpu) : Region := ⟨counterAddress s, 8⟩
def keyBytes (s : Cpu) : Region := ⟨keyAddress s, 32⟩
def rootBytes (s : Cpu) : Region := ⟨rootAddress s, 8⟩
def clockBytes (s : Cpu) : Region := ⟨clockAddress s, 8⟩
def endpointBytes (s : Cpu) : Region := ⟨endpointAddress s, 32⟩
def nonceBytes (s : Cpu) : Region := ⟨nonceAddress s, 12⟩
def senderBytes (s : Cpu) : Region := ⟨senderAddress s, 32⟩
def protocolBytes (pc : Val) : Region := ⟨protocolAddress pc, 6⟩

def dataRegions (s : Cpu) : List Region :=
  [rootBytes s, clockBytes s, endpointBytes s, nonceBytes s, senderBytes s,
   keyBytes s, tableLoan s, protocolBytes s.rip, returnBytes s]

def codeRegions (s : Cpu) (sha : Val) : List Region :=
  [⟨s.rip, extent⟩, ⟨copyBase s.rip, Copy.Image.x86_64.length⟩,
   Random.X86_64.program (randomBase s.rip),
   ⟨nodeFindBase s.rip, NodeFind.Image.x86_64.length⟩,
   ⟨NodeFind.X86_64.target (nodeFindBase s.rip), Discv5.Model.ByteEqual.Image.x86_64Bytes.length⟩,
   ⟨storeBase s.rip, 31⟩, Crypto.X86_64.imageRegion sha]

def InRegions (regions : List Region) (p : Val) : Prop :=
  ∃ r ∈ regions, r.Contains p

def scope (s : Cpu) (sha : Val) : BorrowScope where
  shared p := InRegions (dataRegions s ++ codeRegions s sha ++ [⟨continuation s, 1⟩]) p
  exclusive p := InRegions [stackBytes s, slotLoan s, counterBytes s] p

def Written (s : Cpu) (p : Val) : Prop :=
  InRegions [stackBytes s, writtenSlot s, counterBytes s] p

/-- The loader supplies the linked resident images. The wrapper's 56-byte save
area and each CALL's eight-byte return slot sit above Random's private stack. -/
structure Entry (s : Cpu) (sha : Val) (d : UInt32)
    (authority : Authority) : Prop where
  live : s.ms = none
  forward : s.flags.df = false
  coreBase : 0x25b0 ≤ s.rip.toNat
  frameAvailable : 728 ≤ s.regs.rsp.toNat
  stackAligned : s.regs.rsp.toNat % 16 = 8
  scratchExtent : (scratch s).toNat + 64760 ≤ 2^64
  stateExtent : (root s).toNat + 2096 + NodeFind.slotCount * NodeFind.slotSize ≤ 2^64
  tableNonzero : tableAddress s ≠ 0#64
  dataValid : ∀ r ∈ dataRegions s, r.Valid
  codeValid : ∀ r ∈ codeRegions s sha, r.Valid
  slotValid : (slotLoan s).Valid
  counterValid : (counterBytes s).Valid
  separated : ∀ p, (scope s sha).exclusive p → ¬ (scope s sha).shared p
  stackSlot : (stackBytes s).Disjoint (slotLoan s)
  stackCounter : (stackBytes s).Disjoint (counterBytes s)
  slotCounter : (slotLoan s).Disjoint (counterBytes s)
  codeSeparate : (codeRegions s sha).Pairwise Region.Disjoint
  externalReturn : ¬InRegions (codeRegions s sha) (continuation s)
  returnCanonical : canonical (continuation s) = true
  returnExecutable : authority.executable (continuation s)
  canonicalBytes : ∀ p, (scope s sha).protected p → canonical p = true
  readable : ∀ p, InRegions (dataRegions s ++ codeRegions s sha ++ [stackBytes s, counterBytes s]) p →
    authority.readable p
  executable : ∀ p, InRegions (codeRegions s sha) p → authority.executable p
  writable : ∀ p, (scope s sha).exclusive p → authority.writable p
  wrapper : imageLoaded s.rip s.mem
  copy : Copy.X86_64.ImageLoaded (copyBase s.rip) s.mem
  random : Random.X86_64.Loaded (randomBase s.rip) d s.mem
  shaLoaded : Crypto.X86_64.ImageLoaded sha s.mem
  nodeFind : NodeFind.X86_64.ImageLoaded (nodeFindBase s.rip) s.mem
  compare : Discv5.Model.ByteEqual.X86_64.ImageLoaded
    (NodeFind.X86_64.target (nodeFindBase s.rip)) s.mem
  store : StoreBE.X86_64.ImageLoaded (storeBase s.rip) s.mem
  relocations : Random.X86_64.DirectCall (randomBase s.rip) sha d
  constant : ∀ i : Fin 6, s.mem.read (protocolAddress s.rip + BitVec.ofNat 64 i.val) =
    Image.protocol[i.val]!

end Discv5.ChallengeNew.X86_64
