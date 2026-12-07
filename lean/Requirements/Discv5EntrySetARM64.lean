import Models.Discv5EntrySetARM64Boundary

namespace Discv5.EntrySet.ARM64

open Arm64 Discv5.Baseline
open Discv5.Bucket.ARM64 (Access)

def returnCode : Outcome → Address
  | .full => 1
  | _ => 0

def Result (s t : State) : Prop :=
  let (outcome, updated) := update (oldEntries s) (input s)
  t.readReg64 .x0 = returnCode outcome ∧
    t.mem.read64 (countAddress s) = BitVec.ofNat 64 updated.length ∧
    (entries s t.mem updated.length).map Discv5.EntrySet.Entry.enrPair = updated.map Discv5.EntrySet.Entry.enrPair ∧
    (∀ slot < capacity, ∀ off < slotSize,
      oldByte s t.mem slot off = outputByte outcome (input s) (oldByte s s.mem) (count s) slot off) ∧
    ∀ a, ¬ (stack s).Contains a → ¬ (table s).Contains a → t.mem.cells a = s.mem.cells a

def Span (r : Region) (address : Address) (width : Nat) : Prop :=
  ∀ i < width, r.Contains (address + BitVec.ofNat 64 i)

def permitted (s : State) (codeRegion : Region) (pc : Address)
    (reads writes : Option (Address × Nat)) : Prop :=
  Span codeRegion pc 4 ∧ s.mem.canExec pc 4 = true ∧
    (∀ a w, reads = some (a, w) → (∃ r ∈ readRegions s, Span r a w) ∧ s.mem.canRead a w = true) ∧
    (∀ a w, writes = some (a, w) → (∃ r ∈ writeRegions s, Span r a w) ∧ s.mem.canWrite a w = true)

def Granted (s : State) : Event → Prop
  | .caller observed => permitted s (code s) observed.pc observed.read observed.write
  | .copy observed => permitted s (copyCode s) observed.pc observed.read observed.write

def SamePublic (s u : State) : Prop :=
  s.pc = u.pc ∧ s.sp = u.sp ∧ continuation s = continuation u ∧
    stateAddress s = stateAddress u ∧ keyLoan s = keyLoan u ∧ valueLoan s = valueLoan u ∧
    (input s).key = (input u).key ∧ (oldEntries s).map Discv5.EntrySet.Entry.key =
      (oldEntries u).map Discv5.EntrySet.Entry.key

def Protected (s : State) (a : Address) : Prop :=
  ∃ region ∈ textRegions s ++ readRegions s, region.Contains a

def StableLoans (s u : State) : Prop :=
  ∀ a, Protected s a → s.mem.cells a = u.mem.cells a

/-- Neither the existing values nor the new value bytes drive control flow.
Public inputs include the attempted ENR key even when the table is full.
The fixed deployment context must establish that ARM64 arithmetic and normal
RAM service times depend only on public observations. -/
def publicCost (charge : Event → Nat) (events : List Event) : Nat := (events.map charge).sum

def requirements : Requirements where
  image := arm64Image
  reference := ∀ s t events, Entry s → Completed s t events → Result s t
  abi := ∀ s t events, Entry s → Completed s t events →
    t.status = .Running ∧ t.pc = continuation s ∧ t.sp = s.sp ∧
      ∀ r : BitVec 5, 19 ≤ r.toNat → r.toNat ≤ 30 → t.readReg64 (.gpr r) = s.readReg64 (.gpr r)
  memorySafety := ∀ s t events, Entry s → Completed s t events →
    (∀ event ∈ events, Granted s event) ∧ (∀ a, t.mem.perm a = s.mem.perm a)
  termination := ∀ s, Entry s → ∃ t events, Completed s t events ∧ events.length ≤ 6500 ∧
    ∀ u other, Completed s u other → u = t ∧ other = events
  concurrency := ∀ s u t events, Entry s → Entry u → SamePublic s u → StableLoans s u →
    Completed s t events → ∃ v, Completed u v events ∧ Result u v
  publicTrace := ∀ s u t v events other, Entry s → Entry u → SamePublic s u →
    Completed s t events → Completed u v other → events = other
  disclosure := ∀ s u t v events other, Entry s → Entry u → SamePublic s u →
    Completed s t events → Completed u v other →
    events = other ∧ t.readReg64 .x0 = v.readReg64 .x0 ∧
      ∀ a, ¬ (stack s).Contains a → ¬ (table s).Contains a →
        t.mem.cells a = s.mem.cells a ∧ v.mem.cells a = u.mem.cells a
  timing := ∀ charge s u t v events other, Entry s → Entry u → SamePublic s u →
    Completed s t events → Completed u v other → publicCost charge events = publicCost charge other
  effects := ∀ s t events, Entry s → Completed s t events →
    t.vregs = s.vregs ∧ t.tpidrEl0 = s.tpidrEl0 ∧ t.fpsr = s.fpsr ∧
    t.brk = s.brk ∧ t.fs = s.fs ∧ t.oracleIdx = s.oracleIdx ∧
    t.exclFails = s.exclFails ∧ t.trace = s.trace

end Discv5.EntrySet.ARM64
