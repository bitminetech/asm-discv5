import Models.Discv5CandidateInsertARM64

namespace Discv5.CandidateInsert.ARM64

open Arm64 Discv5.Baseline

def Completed (s t : State) (events : List Access) : Prop :=
  Replay s.pc (returnPC s) s events t ∧ t.pc = returnPC s ∧ t.status = .Running

def Returned (s t : State) : Prop :=
  t.readReg64 .x0 = (if (result s).1 then 1 else 0) ∧
    active (s.setMem t.mem) = (result s).2 ∧
    ((result s).1 = false → ∀ p, (lookupLoan s).Contains p → t.mem.cells p = s.mem.cells p)

def inCode (s : State) (p : Address) : Prop := ∃ r ∈ code s.pc, r.Contains p

def stableLoan (s : State) (p : Address) : Prop :=
  (scratchLoan s).Contains p ∨ (localLoan s).Contains p ∨ (nodeLoan s).Contains p

def writableLoan (s : State) (p : Address) : Prop := (stack s).Contains p ∨ (tableLoan s).Contains p

def readLoan (s : State) (p : Address) : Prop :=
  stableLoan s p ∨ (lookupLoan s).Contains p ∨ (stack s).Contains p

def Granted (s : State) (e : Access) : Prop :=
  s.mem.canExec e.pc 4 = true ∧
    (∀ i < 4, inCode s (e.pc + BitVec.ofNat 64 i)) ∧
    (∀ a n, e.read = some (a, n) → s.mem.canRead a n = true ∧
      ∀ i < n, readLoan s (a + BitVec.ofNat 64 i)) ∧
    (∀ a n, e.write = some (a, n) → s.mem.canWrite a n = true ∧
      ∀ i < n, writableLoan s (a + BitVec.ofNat 64 i))

def OutsideWrites (s t : State) : Prop :=
  ∀ p, ¬writableLoan s p → t.mem.cells p = s.mem.cells p

def Preserved (s t : State) : Prop :=
  t.pc = returnPC s ∧ t.sp = s.sp ∧ t.status = .Running ∧
    ∀ r : BitVec 5, 19 ≤ r.toNat → r.toNat ≤ 30 → t.readReg64 (.gpr r) = s.readReg64 (.gpr r)

/-- The lookup target, local ID and candidate IDs are the public ordering
inputs. Endpoint bytes, keys and candidate status are copied but do not
control the scan or movement of candidates. -/
structure SamePublic (s t : State) : Prop where
  pc : s.pc = t.pc
  sp : s.sp = t.sp
  link : returnPC s = returnPC t
  scratchAddress : scratch s = scratch t
  lookupAddress : lookup s = lookup t
  nodeAddress : node s = node t
  localAddress : localId s = localId t
  localId : identifier s.mem (localId s) = identifier t.mem (localId t)
  targetId : identifier s.mem (lookup s) = identifier t.mem (lookup t)
  inputId : identifier s.mem (node s) = identifier t.mem (node t)
  candidateCount : count s = count t
  candidateIds : ∀ i < count s, identifier s.mem (slot s i) = identifier t.mem (slot t i)

def LoanAgreement (s t : State) : Prop :=
  ∀ p, inCode s p ∨ readLoan s p ∨ writableLoan s p → s.mem.cells p = t.mem.cells p

def cost (latency : Access → Nat) (trace : List Access) : Nat := (trace.map latency).sum

def retirementBudget : Nat := 7000

def requirements : Requirements where
  image := image
  reference := ∀ s t trace, Entry s → Completed s t trace → Returned s t
  abi := ∀ s t trace, Entry s → Completed s t trace → Preserved s t
  memorySafety := ∀ s t trace, Entry s → Completed s t trace →
    (∀ e ∈ trace, Granted s e) ∧ OutsideWrites s t ∧ t.mem.perm = s.mem.perm
  termination := ∀ s, Entry s → ∃ t trace, Completed s t trace ∧ trace.length ≤ retirementBudget ∧
    StepsUntil (program s.pc) (fun current => current.pc = returnPC s) s t ∧
    (∀ u path, Replay s.pc (returnPC s) s path u → path.length ≤ trace.length) ∧
    (∀ u events, Completed s u events → u = t ∧ events = trace)
  concurrency := ∀ s t u trace, Entry s → Entry t → SamePublic s t → LoanAgreement s t →
    Completed s u trace → ∃ v, Completed t v trace ∧ Returned t v ∧ OutsideWrites t v
  publicTrace := ∀ s t u v a b, Entry s → Entry t → SamePublic s t →
    Completed s u a → Completed t v b → a = b
  disclosure := ∀ s t u v a b, Entry s → Entry t → SamePublic s t →
    Completed s u a → Completed t v b → a = b ∧ u.readReg64 .x0 = v.readReg64 .x0
  timing := ∀ latency s t u v a b, Entry s → Entry t → SamePublic s t →
    Completed s u a → Completed t v b → cost latency a = cost latency b
  effects := ∀ s t trace, Entry s → Completed s t trace →
    OutsideWrites s t ∧ t.trace = s.trace ∧ t.oracleIdx = s.oracleIdx ∧
      ∀ e ∈ trace, inCode s e.pc

end Discv5.CandidateInsert.ARM64
