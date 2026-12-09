import Models.Discv5CandidateInsertX86_64Boundary

namespace Discv5.CandidateInsert.X86_64
open X86 Discv5.Baseline

/-- Addresses and identifiers are public; candidate payload and metadata are private. -/
structure SamePublic (s t : Cpu) : Prop where
  pc : s.rip = t.rip
  stack : s.regs.rsp = t.regs.rsp
  link : continuation s = continuation t
  context : scratch s = scratch t
  localAddress : localId s = localId t
  lookupAddress : lookup s = lookup t
  nodeAddress : node s = node t
  localId : identifier s.mem (localId s) = identifier t.mem (localId t)
  targetId : identifier s.mem (lookup s) = identifier t.mem (lookup t)
  incomingId : identifier s.mem (node s) = identifier t.mem (node t)
  countEq : count s = count t
  candidates : ∀ i < count s,
    identifier s.mem (slot s i) = identifier t.mem (slot t i)

def EventGranted (a : Authority) (s : Cpu) (e : Access) : Prop :=
  (∀ n < e.length, (∃ r ∈ code s.rip, r.Contains (e.pc + BitVec.ofNat 64 n)) ∧
    a.exec (e.pc + BitVec.ofNat 64 n) ∧ canonical (e.pc + BitVec.ofNat 64 n) = true) ∧
  (∀ p width, e.read = some (p, width) → ∀ n < width,
    ((contextLoan s).Contains (p + BitVec.ofNat 64 n) ∨ (localLoan s).Contains (p + BitVec.ofNat 64 n) ∨
     (nodeLoan s).Contains (p + BitVec.ofNat 64 n) ∨ (lookupLoan s).Contains (p + BitVec.ofNat 64 n) ∨
     (stack s).Contains (p + BitVec.ofNat 64 n) ∨ (returnSlot s).Contains (p + BitVec.ofNat 64 n)) ∧
    a.read (p + BitVec.ofNat 64 n) ∧ canonical (p + BitVec.ofNat 64 n) = true) ∧
  (∀ p width, e.write = some (p, width) → ∀ n < width,
    ((stack s).Contains (p + BitVec.ofNat 64 n) ∨ (tableLoan s).Contains (p + BitVec.ofNat 64 n)) ∧
    a.write (p + BitVec.ofNat 64 n) ∧ canonical (p + BitVec.ofNat 64 n) = true)

end Discv5.CandidateInsert.X86_64
