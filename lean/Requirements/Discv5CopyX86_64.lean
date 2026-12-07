import Models.Discv5CopyX86_64
import Proofs.Baseline
import Reference.Discv5Copy

namespace Discv5.Copy.X86_64
open X86 Discv5.Baseline

def code (s : Cpu) : Region := ⟨s.rip, Image.x86_64.length⟩
def source (s : Cpu) : Region := ⟨s.regs.rsi, s.regs.rdx.toNat⟩
def destination (s : Cpu) : Region := ⟨s.regs.rdi, s.regs.rdx.toNat⟩
def stack (s : Cpu) : Region := ⟨s.regs.rsp, 8⟩
def continuation (s : Cpu) : Val := s.mem.readSize .q s.regs.rsp

/-- Permission and ownership assignments at the loader/caller boundary.
The source and native return slot remain readable and stable; the
destination remains writable and exclusive. These are ordinary byte
extents in the configured task, without hidden writable aliases. The
pinned x86 model has total memory and does not model page permissions. -/
structure Grants where
  executable : Val → Prop
  readable : Val → Prop
  writable : Val → Prop

structure Entry (g : Grants) (s : Cpu) : Prop where
  loaded : ImageLoaded s.rip s.mem
  live : s.ms = none
  dfClear : s.flags.df = false
  codeValid : (code s).Valid
  sourceValid : (source s).Valid
  destinationValid : (destination s).Valid
  stackValid : (stack s).Valid
  separate : (source s).Disjoint (destination s)
  separateCode : (code s).Disjoint (destination s)
  separateStack : (stack s).Disjoint (destination s)
  stackAligned : s.regs.rsp.toNat % 16 = 8
  canonicalReturn : canonical (continuation s) = true
  externalReturn : ¬(code s).Contains (continuation s)
  returnExecutable : g.executable (continuation s)
  codeGrant : ∀ a, (code s).Contains a → g.executable a
  sourceGrant : ∀ a, (source s).Contains a → g.readable a
  stackGrant : ∀ a, (stack s).Contains a → g.readable a
  destinationGrant : ∀ a, (destination s).Contains a → g.writable a

def Completed (s t : Cpu) (trace : List Observation) : Prop :=
  Retires s.rip (continuation s) s trace t ∧ t.rip = continuation s

def Granted (g : Grants) (s : Cpu) (event : Observation) : Prop :=
  (∀ i, i < event.width → (code s).Contains (event.fetch + BitVec.ofNat 64 i) ∧
    g.executable (event.fetch + BitVec.ofNat 64 i)) ∧
  (∀ a n, event.read = some (a, n) → ∀ i, i < n →
    ((source s).Contains (a + BitVec.ofNat 64 i) ∨ (stack s).Contains (a + BitVec.ofNat 64 i)) ∧
    g.readable (a + BitVec.ofNat 64 i)) ∧
  (∀ a, event.write = some a → (destination s).Contains a ∧ g.writable a)

/-- A peer byte is disjoint from the resident image, the readable source and
return slot, and the writable output. -/
def Outside (s : Cpu) (a : Val) : Prop :=
  ¬(code s).Contains a ∧ ¬(source s).Contains a ∧ ¬(stack s).Contains a ∧ ¬(destination s).Contains a

def RelatedPatch (original patched : Cpu) (a : Val) (b : BitVec 8) : Prop :=
  patched = { original with mem := patched.mem } ∧
    ∀ p, patched.mem.read p = (original.mem.write a b).read p

/-- All extent addresses, length, initial stack and return address are
public. The source bytes may be secret and are declassified through the
written destination. The caller keeps volatile scratch contents private. -/
structure PublicEq (a b : Cpu) : Prop where
  pc : a.rip = b.rip
  dst : a.regs.rdi = b.regs.rdi
  src : a.regs.rsi = b.regs.rsi
  size : a.regs.rdx = b.regs.rdx
  sp : a.regs.rsp = b.regs.rsp
  ret : continuation a = continuation b

/-- The target timing profile charges the verified fetch and byte-address
observations under the same public execution context. Deployment supplies
a memory/core timing profile with no dependence on copied byte values
for REP MOVSB. The pinned x86 model states functional retirement semantics. -/
def time (charge : Observation → Nat) (trace : List Observation) : Nat := (trace.map charge).sum

def requirements : Discv5.Baseline.Requirements where
  image := Image.x86_64
  reference := ∀ g s t trace, Entry g s → Completed s t trace →
    readBytes t.mem s.regs.rdi s.regs.rdx.toNat =
      reference (readBytes s.mem s.regs.rsi s.regs.rdx.toNat) ∧
    t.regs.rax = s.regs.rdi + s.regs.rdx
  abi := ∀ g s t trace, Entry g s → Completed s t trace →
    kept t = kept s ∧ t.regs.rsp = s.regs.rsp + 8 ∧ t.rip = continuation s
  memorySafety := ∀ g s t trace, Entry g s → Completed s t trace →
    (∀ e ∈ trace, Granted g s e) ∧
    ∀ a, ¬(destination s).Contains a → t.mem.read a = s.mem.read a
  termination := ∀ g s, Entry g s →
    (∃ t trace, Completed s t trace ∧ t.ms = none ∧ trace.length = s.regs.rdx.toNat + 4) ∧
    (∀ t trace, Completed s t trace → t.ms = none ∧ trace.length = s.regs.rdx.toNat + 4) ∧
    (∀ t trace, Retires s.rip (continuation s) s trace t →
      t.ms = none ∧ trace.length ≤ s.regs.rdx.toNat + 4)
  concurrency := ∀ g s t trace, Entry g s → Completed s t trace →
    ∀ mid before after, Retires s.rip (continuation s) s before mid →
    Retires s.rip (continuation s) mid after t → trace = before ++ after →
    ∀ a b, Outside s a →
    ∃ t', Retires s.rip (continuation s) {mid with mem := mid.mem.write a b} after t' ∧ RelatedPatch t t' a b
  publicTrace := ∀ ga gb a b af bf ta tb, Entry ga a → Entry gb b → PublicEq a b →
    Completed a af ta → Completed b bf tb → ta = tb ∧ af.rip = bf.rip
  disclosure := ∀ ga gb a b af bf ta tb, Entry ga a → Entry gb b → PublicEq a b →
    readBytes a.mem a.regs.rsi a.regs.rdx.toNat = readBytes b.mem b.regs.rsi b.regs.rdx.toNat →
    Completed a af ta → Completed b bf tb →
    readBytes af.mem a.regs.rdi a.regs.rdx.toNat = readBytes bf.mem b.regs.rdi b.regs.rdx.toNat
  timing := ∀ charge ga gb a b af bf ta tb, Entry ga a → Entry gb b → PublicEq a b →
    Completed a af ta → Completed b bf tb → time charge ta = time charge tb
  effects :=
    (∀ i ∈ instructions, i.op = loadCounter.op ∨ i.op = copyBytes.op ∨ i.op = setResult.op ∨ i.op = ret.op) ∧
    ∀ g s t trace, Entry g s → Completed s t trace →
      t.ms = none ∧ t.fsBase = s.fsBase ∧ t.gsBase = s.gsBase

end Discv5.Copy.X86_64
