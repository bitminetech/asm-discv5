import Models.Discv5LocalRecordARM64Boundary

namespace Discv5.LocalRecord.ARM64

open Arm64 Discv5.Baseline
open Discv5.Bucket.ARM64 (Access)
open EthLib.Networking.Enr

structure Transcript where
  before : List Access
  copy : List Discv5.Copy.ARM64.Observation
  after : List Access

def Transcript.body (trace : Transcript) : List Access := trace.before ++ trace.after

def Transcript.length (trace : Transcript) : Nat := trace.body.length + trace.copy.length

inductive Completed (s : State) : State → Transcript → Prop where
  | short {t : State} {before : List Access} :
      Replay s.pc (retPC s) s before t → t.pc = retPC s → Completed s t ⟨before, [], []⟩
  | copied {u v t : State} {before after : List Access} {copy : List Discv5.Copy.ARM64.Observation} :
      Replay s.pc (retPC s) s before u →
      u.pc = copyPC s.pc →
      u.readReg64 .lr = sitePC s.pc 23 →
      Discv5.Copy.ARM64.Completed u v copy →
      Replay s.pc (retPC s) v after t →
      t.pc = retPC s →
      Completed s t ⟨before, copy, after⟩

def publishedMemory (s : State) (bytes : List (BitVec 8)) : Memory :=
  ((s.mem.write64 (bufferRoot s + 8#64) 24#64).write64 (bufferRoot s + 16#64)
    (BitVec.ofNat 64 bytes.length)).writeBytes (payload s).base bytes

def ResultFor (s t : State) (expected : Option (List (BitVec 8))) : Prop :=
  match expected with
  | none =>
      t.readReg64 .x0 = 1 ∧ ∀ a, ¬(stack s).Contains a → t.mem.cells a = s.mem.cells a
  | some bytes =>
      t.readReg64 .x0 = 0 ∧
      ∀ a, ¬(stack s).Contains a → t.mem.cells a = (publishedMemory s bytes).cells a

def Result (s t : State) : Prop :=
  ResultFor s t (copyRecord (bufferSize s) (sourceBytes s)) ∧
  ∀ record : Enr, Encodes s record → ResultFor s t (ethlibRecord (bufferSize s) record)

def Span (r : Region) (a : Address) (width : Nat) : Prop :=
  ∀ i < width, r.Contains (a + BitVec.ofNat 64 i)

def BodyGranted (s : State) (e : Access) : Prop :=
  s.mem.canExec e.pc 4 = true ∧ Span (callerCode s) e.pc 4 ∧
  (∀ a w, e.read = some (a,w) →
      (Span (stack s) a w ∨ Span (lengthLoan s) a w ∨ Span (sizeLoan s) a w) ∧ s.mem.canRead a w = true) ∧
  (∀ a w, e.write = some (a,w) →
      (Span (stack s) a w ∨ Span (outputHeader s) a w) ∧ s.mem.canWrite a w = true)

def CopyGranted (s : State) (e : Discv5.Copy.ARM64.Observation) : Prop :=
  Span (copyCode s) e.pc 4 ∧
  (∀ i < 4, s.mem.canExec (e.pc + BitVec.ofNat 64 i) 1 = true) ∧
  (∀ a w, e.read = some (a,w) → Span (origin s) a w ∧
    ∀ i < w, s.mem.canRead (a + BitVec.ofNat 64 i) 1 = true) ∧
  (∀ a w, e.write = some (a,w) → Span (payload s) a w ∧
    ∀ i < w, s.mem.canWrite (a + BitVec.ofNat 64 i) 1 = true)

def Nonvolatile (s t : State) : Prop :=
  ∀ r : BitVec 5, 19 ≤ r.toNat → r.toNat ≤ 30 → t.readReg64 (.gpr r) = s.readReg64 (.gpr r)

structure PublicEq (s u : State) : Prop where
  code : s.pc = u.pc
  sp : s.sp = u.sp
  ret : retPC s = retPC u
  cache : stateRoot s = stateRoot u
  buffer : bufferRoot s = bufferRoot u
  bound : bufferSize s = bufferSize u
  length : originSize s = originSize u

def Reborrowed (s u : State) : Prop := ∀ a, Protected s a → s.mem.cells a = u.mem.cells a

/-- The layout, capacity, and cached ENR length are public. The record bytes are
disclosed on success. Time is scoped to a fixed public cost per retirement and
memory access in the supported ordinary-RAM profile. -/
def cost (body : Access → Nat) (copy : Discv5.Copy.ARM64.Observation → Nat) (trace : Transcript) : Nat :=
  (trace.body.map body).sum + (trace.copy.map copy).sum

def observedSystemState (s : State) :=
  (s.vregs, s.tpidrEl0, s.fpsr, s.brk, s.fs, s.oracleIdx, s.exclFails, s.trace, s.symtab)

def requirements : Requirements where
  image := arm64Image words
  reference := ∀ s t trace, Entry s → Completed s t trace → Result s t
  abi := ∀ s t trace, Entry s → Completed s t trace →
    t.status = .Running ∧ t.pc = retPC s ∧ t.sp = s.sp ∧ Nonvolatile s t
  memorySafety := ∀ s t trace, Entry s → Completed s t trace →
    (∀ e ∈ trace.body, BodyGranted s e) ∧ (∀ e ∈ trace.copy, CopyGranted s e) ∧
    (∀ a, t.mem.perm a = s.mem.perm a)
  termination := ∀ s, Entry s → ∃ t trace, Completed s t trace ∧ trace.length ≤ 1535 ∧
    StepsUntil (program s.pc) (fun current => current.pc = retPC s) s t ∧
    (∀ u other, Completed s u other → u = t ∧ other = trace) ∧
    ∀ u, StepsUntil (program s.pc) (fun current => current.pc = retPC s) s u →
      u.pc = retPC s → u = t
  concurrency := ∀ s u t trace, Entry s → Entry u → PublicEq s u → Reborrowed s u →
    Completed s t trace → ∃ v, Completed u v trace ∧ Result u v
  publicTrace := ∀ s u t v trace other, Entry s → Entry u → PublicEq s u →
    Completed s t trace → Completed u v other → trace = other
  disclosure := ∀ s u t v trace other, Entry s → Entry u → PublicEq s u →
    Completed s t trace → Completed u v other → trace = other ∧
    (∀ a, ¬(stack s).Contains a → ¬(bufferLoan s).Contains a →
      t.mem.cells a = s.mem.cells a ∧ v.mem.cells a = u.mem.cells a)
  timing := ∀ body copy s u t v trace other, Entry s → Entry u → PublicEq s u →
    Completed s t trace → Completed u v other → cost body copy trace = cost body copy other
  effects := ∀ s t trace, Entry s → Completed s t trace →
    observedSystemState t = observedSystemState s ∧
      ∀ i < 4, t.mem.cells (retPC s + BitVec.ofNat 64 i) = s.mem.cells (retPC s + BitVec.ofNat 64 i)

end Discv5.LocalRecord.ARM64
