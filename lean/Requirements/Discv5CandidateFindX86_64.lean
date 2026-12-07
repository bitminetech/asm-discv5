import Models.Discv5CandidateFindX86_64

namespace Discv5.CandidateFind.X86_64

open X86 Discv5.Baseline Discv5.Reference.CandidateFind

def Completed (s t : Cpu) (trace : List Access) : Prop :=
  Replay s.rip (continuation s) s trace t ∧ t.rip = continuation s

def Returned (s t : Cpu) : Prop :=
  t.regs.rax = result (lookup s) (request s) (slotData s) (count s)

/-- Candidate IDs and the query identify peers and derive from public ENRs
and network traffic. Only count and indexed candidate IDs are observed.
Spill and nested link slots belong to the caller's exclusive stack loan. -/
def PublicEq (s t : Cpu) : Prop :=
  s.rip = t.rip ∧ s.regs.rsp = t.regs.rsp ∧ continuation s = continuation t ∧
  lookup s = lookup t ∧ needle s = needle t ∧ count s = count t ∧
  (∀ k < 32, request s k = request t k) ∧
  ∀ i < count s, ∀ k < 32, slotData s i k = slotData t i k

def Footprint (s : Cpu) (p : Address) : Prop :=
  (callerCode s).Contains p ∨ (calleeCode s).Contains p ∨ (stack s).Contains p ∨
  (returnSlot s).Contains p ∨ (tableLoan s).Contains p ∨ (needleLoan s).Contains p

def LoanAgreement (s t : Cpu) : Prop := ∀ p, Footprint s p → s.mem.read p = t.mem.read p

def span (region : Region) (address : Address) (width : Nat) : Prop :=
  ∀ j < width, region.Contains (address + BitVec.ofNat 64 j)

def Granted (a : Authority) (s : Cpu) (e : Access) : Prop :=
  (span (callerCode s) e.pc e.length ∨ span (calleeCode s) e.pc e.length) ∧
  (∀ j < e.length, a.exec (e.pc + BitVec.ofNat 64 j) ∧ canonical (e.pc + BitVec.ofNat 64 j) = true) ∧
  (∀ p n, e.read = some (p, n) →
    (span (stack s) p n ∨ span (returnSlot s) p n ∨ span (tableLoan s) p n ∨ span (needleLoan s) p n) ∧
    ∀ j < n, a.read (p + BitVec.ofNat 64 j) ∧ canonical (p + BitVec.ofNat 64 j) = true) ∧
  (∀ p n, e.write = some (p, n) → span (stack s) p n ∧
    ∀ j < n, a.write (p + BitVec.ofNat 64 j) ∧ canonical (p + BitVec.ofNat 64 j) = true)

def bound : Nat := 10 + capacity * 307 + 3 + 8

/-- A platform timing model parameterizes charges for public fetched sites,
control flow, and memory addresses and widths. IMUL's input is the public
candidate index. Physical timing assumes matching platform costs, public
initial microarchitectural state and scheduling, with speculative and
asynchronous effects outside this model. -/
def cost (model : Access → Nat) (trace : List Access) : Nat := (trace.map model).sum

def requirements : Discv5.Baseline.Requirements where
  image := Image.x86_64Bytes
  reference := ∀ a s t trace, Entry a s → Completed s t trace → Returned s t
  abi := ∀ a s t trace, Entry a s → Completed s t trace → ABIFrame s t
  memorySafety := ∀ a s t trace, Entry a s → Completed s t trace →
    (∀ e ∈ trace, Granted a s e) ∧ Frame s t.mem
  termination := ∀ a s, Entry a s →
    (∃ t trace, Completed s t trace ∧ trace.length ≤ bound) ∧
    (∀ t path, Replay s.rip (continuation s) s path t → path.length ≤ bound)
  concurrency := ∀ a b s t u trace, Entry a s → Entry b t → PublicEq s t → LoanAgreement s t →
    Completed s u trace → ∃ v, Completed t v trace ∧ Returned t v ∧ Frame t v.mem
  publicTrace := ∀ a b s t u v x y, Entry a s → Entry b t → PublicEq s t →
    Completed s u x → Completed t v y → x = y
  disclosure := ∀ a b s t u v x y, Entry a s → Entry b t → PublicEq s t →
    Completed s u x → Completed t v y → x = y ∧ u.regs.rax = v.regs.rax ∧ Frame s u.mem ∧ Frame t v.mem
  timing := ∀ model a b s t u v x y, Entry a s → Entry b t → PublicEq s t →
    Completed s u x → Completed t v y → cost model x = cost model y
  effects := ∀ a s t trace, Entry a s → Completed s t trace →
    Frame s t.mem ∧ ambient t = ambient s

end Discv5.CandidateFind.X86_64
