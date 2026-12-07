import Models.Discv5CandidateFindARM64

namespace Discv5.CandidateFind.ARM64

open Arm64 Discv5.Baseline Discv5.Reference.CandidateFind

def Completed (s t : State) (trace : List Access) : Prop :=
  Replay s.pc (returnPC s) s trace t ∧ t.pc = returnPC s

def Returned (s t : State) : Prop :=
  t.readReg64 .x0 = result (lookup s) (request s) (slotData s) (count s)

def OutsideStack (s t : State) : Prop :=
  ∀ p, ¬ (stack s).Contains p → t.mem.cells p = s.mem.cells p

def preserveReg (r : BitVec 5) : Bool :=
  !([0#5, 1, 2, 3, 4, 5, 9, 17].contains r)

def ABIFrame (s t : State) : Prop :=
  t.pc = returnPC s ∧ t.sp = s.sp ∧ t.status = .Running ∧
    ∀ r : BitVec 5, preserveReg r = true → t.readReg64 (.gpr r) = s.readReg64 (.gpr r)

/-- Node IDs in the candidate list and the query come from publicly identified
peers and ENRs. The first matching slot is exposed by the return value. The
caller exclusively loans stack, and only its private spill memory may change.
Endpoint, candidate state, and unused layout bytes do not enter the trace. -/
def PublicEq (s t : State) : Prop :=
  s.pc = t.pc ∧ s.sp = t.sp ∧ returnPC s = returnPC t ∧
    lookup s = lookup t ∧ needle s = needle t ∧ count s = count t ∧
    (∀ k < 32, request s k = request t k) ∧
    ∀ i < count s, ∀ k < 32, slotData s i k = slotData t i k

def Footprint (s : State) (p : Address) : Prop :=
  (callerCode s).Contains p ∨ (calleeCode s).Contains p ∨
    (stack s).Contains p ∨ (tableLoan s).Contains p ∨ (needleLoan s).Contains p

def LoanAgreement (s t : State) : Prop :=
  ∀ p, Footprint s p → s.mem.cells p = t.mem.cells p

def span (r : Region) (a : Address) (n : Nat) : Prop := ∀ i < n, r.Contains (a + BitVec.ofNat 64 i)

def Granted (s : State) (event : Access) : Prop :=
  s.mem.canExec event.pc 4 = true ∧
  (span (callerCode s) event.pc 4 ∨ span (calleeCode s) event.pc 4) ∧
  (∀ a n, event.read = some (a, n) →
    s.mem.canRead a n = true ∧ (span (stack s) a n ∨ span (tableLoan s) a n ∨ span (needleLoan s) a n)) ∧
  (∀ a n, event.write = some (a, n) → s.mem.canWrite a n = true ∧ span (stack s) a n)

def bound : Nat := 10 + capacity * 242 + 4 + 7

/-- Costs are charges for public native sites and for RAM addresses and
widths visible in the trace. Physical time depends on a platform realizing
these costs, including ordinary operand-independent execution, public
starting cache state and scheduling. Speculation and unrelated asynchronous
observations are outside this model. -/
def cost (model : Access → Nat) (trace : List Access) : Nat := (trace.map model).sum

def requirements : Discv5.Baseline.Requirements where
  image := arm64Image Image.arm64Words
  reference := ∀ s t trace, Entry s → Completed s t trace → Returned s t
  abi := ∀ s t trace, Entry s → Completed s t trace → ABIFrame s t
  memorySafety := ∀ s t trace, Entry s → Completed s t trace →
     (∀ e ∈ trace, Granted s e) ∧ OutsideStack s t ∧ ∀ p, t.mem.perm p = s.mem.perm p
  termination := ∀ s, Entry s →
    (∃ t trace, Completed s t trace ∧ trace.length ≤ bound) ∧
    (∀ t path, Replay s.pc (returnPC s) s path t → path.length ≤ bound)
  concurrency := ∀ s t u trace, Entry s → Entry t → PublicEq s t → LoanAgreement s t →
    Completed s u trace → ∃ v, Completed t v trace ∧ Returned t v ∧ OutsideStack t v
  publicTrace := ∀ a b af bf x y, Entry a → Entry b → PublicEq a b →
    Completed a af x → Completed b bf y → x = y
  disclosure := ∀ a b af bf x y, Entry a → Entry b → PublicEq a b →
    Completed a af x → Completed b bf y → x = y ∧ af.readReg64 .x0 = bf.readReg64 .x0 ∧
      OutsideStack a af ∧ OutsideStack b bf
  timing := ∀ model a b af bf x y, Entry a → Entry b → PublicEq a b →
    Completed a af x → Completed b bf y → cost model x = cost model y
  effects := ∀ s t trace, Entry s → Completed s t trace →
    OutsideStack s t ∧ t.oracleIdx = s.oracleIdx ∧ t.trace = s.trace

end Discv5.CandidateFind.ARM64
