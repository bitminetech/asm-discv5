import Models.Discv5EntrySetX86_64Native

namespace Discv5.EntrySet.X86_64
open X86 Discv5.Baseline

def returnCode : Outcome → Address
  | .full => 1#64
  | _ => 0#64

def Result (s t : Cpu) : Prop :=
  let (outcome, updated) := update (oldEntries s) (input s)
  t.regs.rax = returnCode outcome ∧
    t.mem.readSize .q (countAddress s) = BitVec.ofNat 64 updated.length ∧
    (entries s t.mem updated.length).map Discv5.EntrySet.Entry.enrPair = updated.map Discv5.EntrySet.Entry.enrPair ∧
    (∀ slot < capacity, ∀ off < slotSize,
      slotByte s t.mem slot off = outputByte outcome (input s) (slotByte s s.mem) (count s) slot off) ∧
    ∀ a, ¬ (stack s).Contains a → ¬ (table s).Contains a → t.mem.read a = s.mem.read a

def SamePublic (s u : Cpu) : Prop :=
  s.rip = u.rip ∧ s.regs.rsp = u.regs.rsp ∧ continuation s = continuation u ∧
    stateAddress s = stateAddress u ∧ keyLoan s = keyLoan u ∧ valueLoan s = valueLoan u ∧
    (input s).key = (input u).key ∧ (oldEntries s).map Discv5.EntrySet.Entry.key =
      (oldEntries u).map Discv5.EntrySet.Entry.key

def Granted (g : Grants) (s : Cpu) : Event → Prop
  | .caller e =>
    (∀ i < e.width, (callerCode s).Contains (e.fetch + BitVec.ofNat 64 i) ∧
      canonical (e.fetch + BitVec.ofNat 64 i) = true ∧ g.executable (e.fetch + BitVec.ofNat 64 i)) ∧
    (∀ a n, e.read = some (a,n) → ∃ r ∈ readRegions s, ∀ i < n,
      r.Contains (a + BitVec.ofNat 64 i) ∧ canonical (a + BitVec.ofNat 64 i) = true ∧ g.readable (a + BitVec.ofNat 64 i)) ∧
    (∀ a n, e.write = some (a,n) → ∃ r ∈ writeRegions s, ∀ i < n,
      r.Contains (a + BitVec.ofNat 64 i) ∧ canonical (a + BitVec.ofNat 64 i) = true ∧ g.writable (a + BitVec.ofNat 64 i))
  | .copy e =>
    (∀ i < e.width, (copyCode s).Contains (e.fetch + BitVec.ofNat 64 i) ∧
      canonical (e.fetch + BitVec.ofNat 64 i) = true ∧ g.executable (e.fetch + BitVec.ofNat 64 i)) ∧
    (∀ a n, e.read = some (a,n) → ∃ r ∈ readRegions s, ∀ i < n,
      r.Contains (a + BitVec.ofNat 64 i) ∧ canonical (a + BitVec.ofNat 64 i) = true ∧ g.readable (a + BitVec.ofNat 64 i)) ∧
    (∀ a, e.write = some a → ∃ r ∈ writeRegions s,
      r.Contains a ∧ canonical a = true ∧ g.writable a)

def Protected (s : Cpu) (a : Address) : Prop :=
  ∃ r ∈ codeRegions s ++ readRegions s, r.Contains a

def StableLoans (s u : Cpu) : Prop :=
  ∀ a, Protected s a → s.mem.read a = u.mem.read a

def FailureWrite (s : Cpu) : Event → Prop
  | .caller e => ∀ a n, e.write = some (a,n) → ∀ i < n, (stack s).Contains (a + BitVec.ofNat 64 i)
  | .copy _ => False

def publicCost (charge : Event → Nat) (events : List Event) : Nat := (events.map charge).sum

/-- The public trace includes addresses, key bytes and the table's ordered keys.
Timing claims assume a public cost function for the admitted instructions and RAM. -/
def requirements : Requirements where
  image := Image.x86_64
  reference := (∀ g s t events, Entry g s → Completed s t events → Result s t) ∧
    ∀ g s t events, Entry g s → Completed s t events → t.regs.rax ≠ 0#64 →
      t.regs.rax = 1#64 ∧ (∀ a, ¬(stack s).Contains a → t.mem.read a = s.mem.read a) ∧
        ∀ e ∈ events, FailureWrite s e
  abi := ∀ g s t events, Entry g s → Completed s t events →
    t.rip = continuation s ∧ t.ms = none ∧ t.regs.rsp = s.regs.rsp+8#64 ∧
    t.regs.rbx = s.regs.rbx ∧ t.regs.rbp = s.regs.rbp ∧ t.regs.r12 = s.regs.r12 ∧
    t.regs.r13 = s.regs.r13 ∧ t.regs.r14 = s.regs.r14 ∧ t.regs.r15 = s.regs.r15
  memorySafety := ∀ g s t events, Entry g s → Completed s t events → ∀ e ∈ events, Granted g s e
  termination := (∀ g s, Entry g s → ∃ t events, Completed s t events ∧ events.length ≤ 6500 ∧
    ∀ u other, Completed s u other → u = t ∧ other = events) ∧
    ∀ g s, Entry g s → ∃ t n, NativeRun s.rip (continuation s) s n t ∧
      t.rip = continuation s ∧ t.ms = none ∧ n ≤ 6500 ∧
      ∀ u m, NativeRun s.rip (continuation s) s m u →
        ∃ k, NativeRun s.rip (continuation s) u k t ∧ m+k=n
  concurrency := ∀ g h s u t events, Entry g s → Entry h u → SamePublic s u → StableLoans s u →
    Completed s t events → ∃ v, Completed u v events ∧ Result u v
  publicTrace := ∀ g h s u t v events other, Entry g s → Entry h u → SamePublic s u →
    Completed s t events → Completed u v other → events = other
  disclosure := ∀ g h s u t v events other, Entry g s → Entry h u → SamePublic s u →
    Completed s t events → Completed u v other → events = other ∧ t.regs.rax = v.regs.rax ∧
      ∀ a, ¬(stack s).Contains a → ¬(table s).Contains a →
        t.mem.read a = s.mem.read a ∧ v.mem.read a = u.mem.read a
  timing := ∀ charge g h s u t v events other, Entry g s → Entry h u → SamePublic s u →
    Completed s t events → Completed u v other → publicCost charge events = publicCost charge other
  effects := ∀ g s t events, Entry g s → Completed s t events →
    t.flags.df = s.flags.df ∧ t.fsBase = s.fsBase ∧ t.gsBase = s.gsBase ∧ t.oracle.bits = s.oracle.bits

end Discv5.EntrySet.X86_64
