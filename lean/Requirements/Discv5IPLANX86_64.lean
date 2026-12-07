import Models.Discv5IPLANX86_64Path
import Proofs.Baseline

namespace Discv5.IPLAN.X86_64
open X86 Discv5.Baseline

def code (s : Cpu) : Region := ⟨s.rip, Image.x86_64.length⟩
def input (s : Cpu) : Region := ⟨s.regs.rdi + 8, 24⟩
def stack (s : Cpu) : Region := ⟨s.regs.rsp, 8⟩

/-- The loader and caller attest canonical ordinary memory and stable code,
endpoint and return-slot reads under concurrent execution. Their mapping
has no writable aliases into the stable extents. The pinned x86 model's
memory is total, so permissions are external to the machine state. -/
structure Grants where
  executable : Val → Prop
  readable : Val → Prop

structure Entry (g : Grants) (s : Cpu) : Prop where
  loaded : ImageLoaded s.rip s.mem
  running : s.ms = none
  codeValid : (code s).Valid
  endpointValid : (Region.mk s.regs.rdi 32).Valid
  stackValid : (stack s).Valid
  familyValid : inputFamily s = 4 ∨ inputFamily s = 6
  stackAligned : s.regs.rsp.toNat % 16 = 8
  canonicalReturn : canonical (continuation s) = true
  returnOutside : ¬(code s).Contains (continuation s)
  returnExecutable : g.executable (continuation s)
  codeGrant : ∀ a, (code s).Contains a → canonical a = true ∧ g.executable a
  inputGrant : ∀ a, (input s).Contains a → canonical a = true ∧ g.readable a
  stackGrant : ∀ a, (stack s).Contains a → canonical a = true ∧ g.readable a

def Completed (s t : Cpu) (trace : List Observation) : Prop :=
  Replay s.rip (continuation s) s trace t ∧ t.rip = continuation s ∧ t.ms = none

def Granted (g : Grants) (s : Cpu) (e : Observation) : Prop :=
  AtSite s.rip e ∧
  (∀ i < e.width, (code s).Contains (e.pc + BitVec.ofNat 64 i) ∧
    canonical (e.pc + BitVec.ofNat 64 i) = true ∧ g.executable (e.pc + BitVec.ofNat 64 i)) ∧
  (∀ a n, e.read = some (a, n) → ∀ i < n,
    ((input s).Contains (a + BitVec.ofNat 64 i) ∨ (stack s).Contains (a + BitVec.ofNat 64 i)) ∧
    canonical (a + BitVec.ofNat 64 i) = true ∧ g.readable (a + BitVec.ofNat 64 i))

/-- Peers may write ordinary bytes with backing disjoint from the loader
and caller's stable extents. -/
def Outside (s : Cpu) (a : Val) : Prop :=
  ¬(code s).Contains a ∧ ¬(input s).Contains a ∧ ¬(stack s).Contains a

def patch (s : Cpu) (a : Val) (b : BitVec 8) : Cpu := {s with mem := s.mem.write a b}

/-- The family and 16 address bytes are public. Of architecturally volatile
state, the caller publishes only the Boolean classifier result. -/
structure PublicEq (a b : Cpu) : Prop where
  pc : a.rip = b.rip
  endpoint : a.regs.rdi = b.regs.rdi
  family : inputFamily a = inputFamily b
  address : inputAddress a = inputAddress b
  sp : a.regs.rsp = b.regs.rsp
  link : continuation a = continuation b

/-- Timing is scoped to a fixed public microarchitectural context with
instruction and ordinary-RAM latency determined by public events. All branch
decisions, instruction operands loaded from memory, and effective addresses
for this leaf classifier are public. The hardware profile must not expose
additional latency from the volatile input registers or flags. -/
def time (cost : Observation → Nat) (trace : List Observation) : Nat := (trace.map cost).sum

def requirements : Requirements where
  image := Image.x86_64
  reference := ∀ g s t trace, Entry g s → Completed s t trace →
    t.regs.rax = reference (inputFamily s) (inputAddress s)
  abi := ∀ g s t trace, Entry g s → Completed s t trace →
    t.rip = continuation s ∧ t.regs.rsp = s.regs.rsp + 8 ∧ kept t = kept s
  memorySafety := ∀ g s t trace, Entry g s → Completed s t trace →
    (∀ event ∈ trace, Granted g s event) ∧ t.mem = s.mem
  termination := ∀ g s, Entry g s → ∃ t trace, Completed s t trace ∧ trace.length ≤ 32 ∧
    (∀ other events, Completed s other events → other = t ∧ events = trace) ∧
    ∀ mid prefixTrace, Replay s.rip (continuation s) s prefixTrace mid → prefixTrace.length ≤ 32
  concurrency := ∀ g s t trace, Entry g s → Completed s t trace →
    ∀ a b, Outside s a → ∀ mid head tail,
      Replay s.rip (continuation s) s head mid →
      Replay s.rip (continuation s) mid tail t → trace = head ++ tail →
      Replay s.rip (continuation s) (patch mid a b) tail (patch t a b)
  publicTrace := ∀ ga gb a b af bf ta tb, Entry ga a → Entry gb b → PublicEq a b →
    Completed a af ta → Completed b bf tb → ta = tb ∧ af.rip = bf.rip
  disclosure := ∀ ga gb a b af bf ta tb, Entry ga a → Entry gb b → PublicEq a b →
    Completed a af ta → Completed b bf tb → af.regs.rax = bf.regs.rax
  timing := ∀ cost ga gb a b af bf ta tb, Entry ga a → Entry gb b → PublicEq a b →
    Completed a af ta → Completed b bf tb → time cost ta = time cost tb
  effects :=
    (∀ i ∈ instructions, ReadOnly i) ∧ ∀ g s t trace, Entry g s → Completed s t trace →
      kept t = kept s ∧ t.mem = s.mem

end Discv5.IPLAN.X86_64
