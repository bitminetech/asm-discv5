import Models.Discv5LocalRecordX86_64Boundary

namespace Discv5.LocalRecord.X86_64

open X86 Discv5.Baseline
open EthLib.Networking.Enr

structure Transcript where
  before : List Access
  copy : List Discv5.Copy.X86_64.Observation
  after : List Access

def Transcript.body (t : Transcript) : List Access := t.before ++ t.after

def Transcript.length (t : Transcript) : Nat := t.body.length + t.copy.length

inductive Completed (s : Cpu) : Cpu → Transcript → Prop where
  | short {t : Cpu} {before : List Access} :
      Replay s.rip (continuation s) s before t → t.rip = continuation s → Completed s t ⟨before, [], []⟩
  | copied {a b t : Cpu} {before after : List Access} {copy : List Discv5.Copy.X86_64.Observation} :
      Replay s.rip (continuation s) s before a →
      a.rip = copyPC s.rip →
      Discv5.Copy.X86_64.continuation a = sitePC s.rip 22 →
      Discv5.Copy.X86_64.Completed a b copy →
      Replay s.rip (continuation s) b after t →
      t.rip = continuation s →
      Completed s t ⟨before, copy, after⟩

def publishedMemory (s : Cpu) (bytes : List (BitVec 8)) : Mem :=
  let header := (s.mem.writeSize .q (bufferRoot s + 8#64) 24#64).writeSize .q (bufferRoot s + 16#64)
    (BitVec.ofNat 64 bytes.length)
  Discv5.Copy.X86_64.writeBytes header (payload s).base bytes

def ResultFor (s t : Cpu) (expected : Option (List (BitVec 8))) : Prop :=
  match expected with
  | none => t.regs.rax = 1 ∧ ∀ a, ¬(stack s).Contains a → t.mem.read a = s.mem.read a
  | some bytes =>
    t.regs.rax = 0 ∧ ∀ a, ¬(stack s).Contains a → t.mem.read a = (publishedMemory s bytes).read a

def Result (s t : Cpu) : Prop :=
  ResultFor s t (copyRecord (bufferSize s) (sourceBytes s)) ∧
    ∀ record : Enr, Encodes s record → ResultFor s t (ethlibRecord (bufferSize s) record)

def BodyGranted (g : Grants) (s : Cpu) (e : Access) : Prop :=
  (∀ i < e.width, (callerCode s).Contains (e.pc + BitVec.ofNat 64 i) ∧ g.executable (e.pc + BitVec.ofNat 64 i)) ∧
  (∀ a w, e.read = some (a,w) → ∀ i < w,
    (∃ r ∈ stack s :: sources s, r.Contains (a + BitVec.ofNat 64 i)) ∧ g.readable (a + BitVec.ofNat 64 i)) ∧
  (∀ a w, e.write = some (a,w) → ∀ i < w,
    ((stack s).Contains (a + BitVec.ofNat 64 i) ∨ (outputHeader s).Contains (a + BitVec.ofNat 64 i)) ∧
      g.writable (a + BitVec.ofNat 64 i))

def CopyGranted (g : Grants) (s : Cpu) (e : Discv5.Copy.X86_64.Observation) : Prop :=
  (∀ i < e.width, (copyCode s).Contains (e.fetch + BitVec.ofNat 64 i) ∧ g.executable (e.fetch + BitVec.ofNat 64 i)) ∧
  (∀ a w, e.read = some (a,w) → ∀ i < w,
    ((origin s).Contains (a + BitVec.ofNat 64 i) ∨ (stack s).Contains (a + BitVec.ofNat 64 i)) ∧
      g.readable (a + BitVec.ofNat 64 i)) ∧
  (∀ a, e.write = some a → (payload s).Contains a ∧ g.writable a)

def Nonvolatile (s t : Cpu) : Prop :=
  ∀ r ∈ [GPR.rbx, .rbp, .r12, .r13, .r14, .r15], t.regs.get r = s.regs.get r

structure PublicEq (s u : Cpu) : Prop where
  pc : s.rip = u.rip
  sp : s.regs.rsp = u.regs.rsp
  ret : continuation s = continuation u
  cache : stateRoot s = stateRoot u
  buffer : bufferRoot s = bufferRoot u
  capacity : bufferSize s = bufferSize u
  length : originSize s = originSize u

def Reborrowed (s u : Cpu) : Prop :=
  ∀ a, (∃ r ∈ stack s :: bufferLoan s :: (textRegions s ++ sources s), r.Contains a) →
    u.mem.read a = s.mem.read a

/-- Public addresses, capacity and cached length determine the trace. The
ordinary memory and REP MOVSB profile charges each public retirement and
address observation independently of the copied byte values. -/
def cost (body : Access → Nat) (copy : Discv5.Copy.X86_64.Observation → Nat) (trace : Transcript) : Nat :=
  (trace.body.map body).sum + (trace.copy.map copy).sum

def keptEffects (s : Cpu) := (s.fsBase, s.gsBase, s.xmm, s.mxcsr, s.mmx, s.flags.df)

def requirements : Requirements where
  image := image
  reference := ∀ g s t trace, Entry g s → Completed s t trace → Result s t
  abi := ∀ g s t trace, Entry g s → Completed s t trace →
    t.ms = none ∧ t.rip = continuation s ∧ t.regs.rsp = s.regs.rsp + 8#64 ∧ Nonvolatile s t
  memorySafety := ∀ g s t trace, Entry g s → Completed s t trace →
    (∀ e ∈ trace.body, BodyGranted g s e) ∧ (∀ e ∈ trace.copy, CopyGranted g s e)
  termination := ∀ g s, Entry g s → ∃ t trace, Completed s t trace ∧ trace.length ≤ 335 ∧
    ∀ v other, Completed s v other → v = t ∧ other = trace
  concurrency := ∀ ga gb s u t trace, Entry ga s → Entry gb u → PublicEq s u → Reborrowed s u →
    Completed s t trace → ∃ v, Completed u v trace ∧ Result u v
  publicTrace := ∀ ga gb s u t v trace other, Entry ga s → Entry gb u → PublicEq s u →
    Completed s t trace → Completed u v other → trace = other
  disclosure := ∀ ga gb s u t v trace other, Entry ga s → Entry gb u → PublicEq s u →
    Completed s t trace → Completed u v other → trace = other ∧
      ∀ a, ¬(stack s).Contains a → ¬(bufferLoan s).Contains a →
        t.mem.read a = s.mem.read a ∧ v.mem.read a = u.mem.read a
  timing := ∀ body copy ga gb s u t v trace other, Entry ga s → Entry gb u → PublicEq s u →
    Completed s t trace → Completed u v other → cost body copy trace = cost body copy other
  effects := ∀ g s t trace, Entry g s → Completed s t trace →
    keptEffects t = keptEffects s ∧ t.oracle.bits = s.oracle.bits

end Discv5.LocalRecord.X86_64
