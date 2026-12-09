import Models.Discv5CandidateInsertX86_64Native
import Reference.Discv5CandidateInsert

namespace Discv5.CandidateInsert.X86_64
open X86 Discv5.Baseline

abbrev Address := BitVec 64

def scratch (s : Cpu) : Address := s.regs.rdi
def lookup (s : Cpu) : Address := s.regs.rsi
def node (s : Cpu) : Address := s.regs.rdx
def statePtr (s : Cpu) : Address := s.mem.readSize .q (scratch s + 8#64)
def localId (s : Cpu) : Address := statePtr s + 72#64
def countAddress (s : Cpu) : Address := lookup s + 48#64
def count (s : Cpu) : Nat := (s.mem.readSize .q (countAddress s)).toNat
def slot (s : Cpu) (i : Nat) : Address := Reference.CandidateFind.slotAddress (lookup s) i

def contextLoan (s : Cpu) : Region := ⟨scratch s + 8#64, 8⟩
def localLoan (s : Cpu) : Region := ⟨localId s, 32⟩
def nodeLoan (s : Cpu) : Region := ⟨node s, 104⟩
def lookupLoan (s : Cpu) : Region := ⟨lookup s, Reference.CandidateFind.lookupSize⟩
def tableLoan (s : Cpu) : Region := ⟨countAddress s, Reference.CandidateFind.lookupSize - 48⟩
def callerStack (s : Cpu) : Region := ⟨s.regs.rsp - 64#64, 64⟩
def childStack (s : Cpu) : Region := ⟨s.regs.rsp - 128#64, 64⟩
def returnSlot (s : Cpu) : Region := ⟨s.regs.rsp, 8⟩
def continuation (s : Cpu) : Address := s.mem.readSize .q s.regs.rsp

def identifier (memory : Mem) (a : Address) : Discv5.LogDistance.NodeId :=
  Reference.Closer.pack (fun i => memory.read (a + BitVec.ofNat 64 i)) 0 32

def readNode (memory : Mem) (a : Address) : Node :=
  ⟨identifier memory a, (List.range 72).map fun i => memory.read (a + 32#64 + BitVec.ofNat 64 i)⟩

def readSlot (initial current : Cpu) (i : Nat) : Candidate :=
  ⟨readNode current.mem (slot initial i), current.mem.readSize .q (slot initial i + 104#64)⟩

def active (initial current : Cpu) : List Candidate :=
  (List.range (current.mem.readSize .q (countAddress initial)).toNat).map (readSlot initial current)

def result (s : Cpu) : Bool × List Candidate :=
  reference (identifier s.mem (localId s)) (identifier s.mem (lookup s))
    (readNode s.mem (node s)) (active s s)

def callerCode (base : Address) : Region := ⟨base, image.length⟩
def code (base : Address) : List Region :=
  [callerCode base,
   ⟨equalPC base, Discv5.Model.ByteEqual.Image.x86_64Bytes.length⟩,
   ⟨findPC base, Discv5.CandidateFind.Image.x86_64Bytes.length⟩,
   ⟨closerPC base, Discv5.Model.Closer.Image.x86_64Bytes.length⟩,
   ⟨copyPC base, Discv5.Copy.Image.x86_64.length⟩]

def stack (s : Cpu) : Region := ⟨s.regs.rsp - 128#64, 128⟩

abbrev Authority := Discv5.CandidateFind.X86_64.Authority
abbrev Readable := Discv5.CandidateFind.X86_64.Readable
abbrev Executable := Discv5.CandidateFind.X86_64.Executable

structure Entry (authority : Authority) (s : Cpu) : Prop where
  running : s.ms = none
  directionClear : s.flags.df = false
  callerImage : ImageLoaded s.rip s.mem
  equalImage : Discv5.Model.ByteEqual.X86_64.ImageLoaded (equalPC s.rip) s.mem
  findImage : Discv5.CandidateFind.X86_64.ImageLoaded (findPC s.rip) s.mem
  closerImage : Discv5.Model.Closer.X86_64.ImageLoaded (closerPC s.rip) s.mem
  copyImage : Discv5.Copy.X86_64.ImageLoaded (copyPC s.rip) s.mem
  codeBelow : 11264 ≤ s.rip.toNat
  codeValid : ∀ r ∈ code s.rip, r.Valid
  stackLower : 128 ≤ s.regs.rsp.toNat
  stackAligned : s.regs.rsp.toNat % 16 = 8
  contextValid : (scratch s).toNat + 16 ≤ 2^64
  localValid : (statePtr s).toNat + 104 ≤ 2^64
  nodeValid : (nodeLoan s).Valid
  lookupValid : (lookupLoan s).Valid
  returnValid : (returnSlot s).Valid
  countLimit : count s ≤ capacity
  executable : ∀ r ∈ code s.rip, Executable authority.toAuthority r
  readable : ∀ r ∈ [contextLoan s, localLoan s, nodeLoan s, lookupLoan s, stack s, returnSlot s],
    Readable authority.toAuthority r
  writable : ∀ a, (stack s).Contains a ∨ (tableLoan s).Contains a → authority.write a
  writableSeparate : ∀ r ∈ code s.rip ++ [contextLoan s, localLoan s, nodeLoan s, returnSlot s],
    r.Disjoint (stack s) ∧ r.Disjoint (tableLoan s)
  stackLookup : (lookupLoan s).Disjoint (stack s)
  returnCanonical : canonical (continuation s) = true
  returnExecutable : authority.exec (continuation s)
  returnOutside : ∀ r ∈ code s.rip ++ [stack s, tableLoan s], ¬r.Contains (continuation s)

end Discv5.CandidateInsert.X86_64
