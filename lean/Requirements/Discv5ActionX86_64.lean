import Models.Discv5ActionX86_64

namespace Discv5.Action.X86_64

open X86 Discv5.Baseline

inductive Transcript where
  | rejected (body : List Access)
  | appended (before : List Access) (zero : List Discv5.Zero.X86_64.Observation) (after : List Access)

def Transcript.body : Transcript → List Access
  | .rejected body => body
  | .appended before _ after => before ++ after

def Transcript.child : Transcript → List Discv5.Zero.X86_64.Observation
  | .rejected _ => []
  | .appended _ events _ => events

def Transcript.length (trace : Transcript) : Nat := trace.body.length + trace.child.length

inductive Completed (s : Cpu) : Cpu → Transcript → Prop where
  | rejected {t : Cpu} {body : List Access} :
      Replay s.rip (continuation s) s body t → t.rip = continuation s → Completed s t (.rejected body)
  | appended {u v t : Cpu} {before after : List Access} {zero : List Discv5.Zero.X86_64.Observation} :
      Replay s.rip (continuation s) s before u → u.rip = target s.rip →
      Discv5.Zero.X86_64.continuation u = resume s.rip → Discv5.Zero.X86_64.Completed u v zero →
      Replay s.rip (continuation s) v after t → t.rip = continuation s → Completed s t (.appended before zero after)

def SamePublic (s t : Cpu) : Prop := s.rip = t.rip ∧ s.regs.rsp = t.regs.rsp ∧
  continuation s = continuation t ∧ scratchField s = scratchField t ∧ buffer s = buffer t ∧
  capacity s = capacity t ∧ used s = used t ∧ size s = size t

def ResultBytes (s : Cpu) (a : Address) : Prop :=
  (Region.mk (countField s) 8).Contains a ∨ (Region.mk (output s) (size s)).Contains a

def Result (s t : Cpu) : Prop :=
  match reference (capacity s) (used s) (size s) (kind s) with
  | none => t.regs.rax = 0 ∧ ∀ a, ¬ (stack s).Contains a → t.mem.read a = s.mem.read a
  | some action => t.regs.rax = output s ∧
      t.mem.readSize .q (countField s) = BitVec.ofNat 64 action.usedAfter ∧
      (∀ i < action.length, t.mem.read (output s + BitVec.ofNat 64 i) = action.byte i) ∧
      ∀ a, ¬ (stack s).Contains a → ¬ ResultBytes s a → t.mem.read a = s.mem.read a

def ReadZone (s : Cpu) (p : Address) : Prop :=
  (stack s).Contains p ∨ (returnSlot s).Contains p ∨ (scratchLoan s).Contains p ∨ (loan s).Contains p

def WriteZone (s : Cpu) (p : Address) : Prop := (stack s).Contains p ∨ (loan s).Contains p

def Protected (s : Cpu) (p : Address) : Prop :=
  (callerCode s).Contains p ∨ (childCode s).Contains p ∨ ReadZone s p

def Reborrowed (s t : Cpu) : Prop := ∀ a, Protected s a → s.mem.read a = t.mem.read a

def BodyGranted (g : Grants) (s : Cpu) (e : Access) : Prop :=
  (∀ i < e.width, let p := e.pc + BitVec.ofNat 64 i
    (callerCode s).Contains p ∧ g.executable p ∧ canonical p = true) ∧
  (∀ a w, e.read = some (a,w) → ∀ i < w, let p := a + BitVec.ofNat 64 i
    ReadZone s p ∧ g.readable p ∧ canonical p = true) ∧
  ∀ a w, e.write = some (a,w) → ∀ i < w, let p := a + BitVec.ofNat 64 i
    WriteZone s p ∧ g.writable p ∧ canonical p = true

def ChildGranted (g : Grants) (s : Cpu) (e : Discv5.Zero.X86_64.Observation) : Prop :=
  (∀ i < e.width, let p := e.fetch + BitVec.ofNat 64 i
    (childCode s).Contains p ∧ g.executable p ∧ canonical p = true) ∧
  (∀ a w, e.read = some (a,w) → ∀ i < w, let p := a + BitVec.ofNat 64 i
    (stack s).Contains p ∧ g.readable p ∧ canonical p = true) ∧
  ∀ a, e.write = some a → (loan s).Contains a ∧ g.writable a ∧ canonical a = true

def PublicCost (body : Access → Nat) (callee : Discv5.Zero.X86_64.Observation → Nat) (trace : Transcript) : Nat :=
  (trace.body.map body).sum + (trace.child.map callee).sum

def Footprint (s : Cpu) (trace : Transcript) (p : Address) : Prop :=
  (∃ e ∈ trace.body, (∃ i < e.width, p = e.pc + BitVec.ofNat 64 i) ∨
    ∃ a w, (e.read = some (a,w) ∨ e.write = some (a,w)) ∧ ∃ i < w, p = a + BitVec.ofNat 64 i) ∨
  (∃ e ∈ trace.child, (∃ i < e.width, p = e.fetch + BitVec.ofNat 64 i) ∨
    (∃ a w, e.read = some (a,w) ∧ ∃ i < w, p = a + BitVec.ofNat 64 i) ∨ e.write = some p) ∨
  p = continuation s

/-- The caller publishes the extent, sizes and addresses that govern the trace.
The action kind is written into the reserved record. Physical timing assumes
the declared cost profile applies to the admitted mappings and instructions. -/
def requirements : Requirements where
  image := image
  reference := ∀ g extent s t trace, Entry g extent s → Completed s t trace → Result s t
  abi := ∀ g extent s t trace, Entry g extent s → Completed s t trace → t.rip = continuation s ∧
    t.ms = none ∧ t.regs.rsp = s.regs.rsp + 8#64 ∧
    (∀ r : GPR, r ∈ [.rbx, .rbp, .r12, .r13, .r14, .r15] → t.regs.get r = s.regs.get r)
  memorySafety := ∀ g extent s t trace, Entry g extent s → Completed s t trace →
    (∀ e ∈ trace.body, BodyGranted g s e) ∧ (∀ e ∈ trace.child, ChildGranted g s e)
  termination := ∀ g extent s, Entry g extent s → ∃ t trace, Completed s t trace ∧ trace.length ≤ 40 + size s ∧
    ∀ u other, Completed s u other → u = t ∧ other = trace
  concurrency :=
    (∀ g extent s t trace, Entry g extent s → Completed s t trace →
      ∀ a, Footprint s trace a → Protected s a ∨ a = continuation s) ∧
    ∀ g g' extent extent' s u t trace, Entry g extent s → Entry g' extent' u → SamePublic s u →
      Reborrowed s u → kind s = kind u → Completed s t trace → ∃ v, Completed u v trace ∧ Result u v
  publicTrace := ∀ ga gb ea eb s u t v trace other, Entry ga ea s → Entry gb eb u → SamePublic s u →
    Completed s t trace → Completed u v other → trace = other
  disclosure := ∀ ga gb ea eb s u t v trace other, Entry ga ea s → Entry gb eb u → SamePublic s u →
    Completed s t trace → Completed u v other → trace = other ∧ t.regs.rax = v.regs.rax
  timing := ∀ body child ga gb ea eb s u t v trace other, Entry ga ea s → Entry gb eb u → SamePublic s u →
    Completed s t trace → Completed u v other → PublicCost body child trace = PublicCost body child other
  effects := ∀ g extent s t trace, Entry g extent s → Completed s t trace →
    t.flags.df = s.flags.df ∧ t.fsBase = s.fsBase ∧ t.gsBase = s.gsBase ∧ t.oracle.bits = s.oracle.bits

end Discv5.Action.X86_64
