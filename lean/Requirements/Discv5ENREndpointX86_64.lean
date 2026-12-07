import Models.Discv5ENREndpointX86_64Trace
import Proofs.Baseline
import Reference.Discv5ENREndpointEthLib

namespace Discv5.ENREndpoint.X86_64

open X86 Discv5.Baseline

def code (s : Cpu) : Region := ⟨s.rip, Image.x86_64.length⟩
def input (s : Cpu) : Region := ⟨source s + 80#64, 48⟩
def output (s : Cpu) : Region := ⟨destination s, 32⟩
def stack (s : Cpu) : Region := ⟨s.regs.rsp, 8⟩

def readEndpoint (m : Mem) (p : Val) : Endpoint :=
  ⟨m.readSize .q p, m.readSize .q (p + 8#64), m.readSize .q (p + 16#64), m.readSize .q (p + 24#64)⟩

/-- The pinned X86 model uses total ordinary RAM. Loader and caller attest
canonical executable bytes, readable record and stack and exclusive
writable endpoint bytes without live aliases into the other extents. -/
structure Grants where
  executable : Val → Prop
  readable : Val → Prop
  writable : Val → Prop

structure Entry (g : Grants) (s : Cpu) : Prop where
  loaded : ImageLoaded s.rip s.mem
  live : s.ms = none
  codeValid : (code s).Valid
  inputValid : (Region.mk (source s) 128).Valid
  outputValid : (output s).Valid
  stackValid : (stack s).Valid
  separateInput : (input s).Disjoint (output s)
  separateCode : (code s).Disjoint (output s)
  separateStack : (stack s).Disjoint (output s)
  aligned : s.regs.rsp.toNat % 16 = 8
  returnCanonical : canonical (continuation s) = true
  returnExecutable : g.executable (continuation s)
  returnOutside : ¬(code s).Contains (continuation s)
  codeGrant : ∀ a, (code s).Contains a → canonical a = true ∧ g.executable a
  inputGrant : ∀ a, (input s).Contains a → canonical a = true ∧ g.readable a
  outputGrant : ∀ a, (output s).Contains a → canonical a = true ∧ g.writable a
  stackGrant : ∀ a, (stack s).Contains a → canonical a = true ∧ g.readable a

def Completed (s t : Cpu) (trace : List Observation) : Prop :=
  Replay s.rip (continuation s) s trace t ∧ t.rip = continuation s ∧ t.ms = none

def Granted (g : Grants) (s : Cpu) (e : Observation) : Prop :=
  (∀ i < e.width, (code s).Contains (e.pc + BitVec.ofNat 64 i) ∧
    canonical (e.pc + BitVec.ofNat 64 i) = true ∧ g.executable (e.pc + BitVec.ofNat 64 i)) ∧
  (∀ a n, e.read = some (a, n) → ∀ i < n,
    ((input s).Contains (a + BitVec.ofNat 64 i) ∨ (stack s).Contains (a + BitVec.ofNat 64 i)) ∧
    canonical (a + BitVec.ofNat 64 i) = true ∧ g.readable (a + BitVec.ofNat 64 i)) ∧
  (∀ a n, e.write = some (a, n) → ∀ i < n,
    (output s).Contains (a + BitVec.ofNat 64 i) ∧
    canonical (a + BitVec.ofNat 64 i) = true ∧ g.writable (a + BitVec.ofNat 64 i))

def Outside (s : Cpu) (a : Val) : Prop :=
  ¬(code s).Contains a ∧ ¬(input s).Contains a ∧ ¬(output s).Contains a ∧ ¬(stack s).Contains a

def RelatedPatch (original patched : Cpu) (a : Val) (b : BitVec 8) : Prop :=
  patched = {original with mem := patched.mem} ∧
    ∀ p, patched.mem.read p = (original.mem.write a b).read p

structure PublicEq (a b : Cpu) : Prop where
  pc : a.rip = b.rip
  pointer : source a = source b
  target : destination a = destination b
  stack : a.regs.rsp = b.regs.rsp
  link : continuation a = continuation b
  layout4 : route4 (fields a.mem (source a)) = route4 (fields b.mem (source b))
  layout6 : route6 (fields a.mem (source a)) = route6 (fields b.mem (source b))
  specific6 : (fields a.mem (source a)).presence.getLsbD 3 = (fields b.mem (source b)).presence.getLsbD 3
  inherit4 : (fields a.mem (source a)).presence.getLsbD 1 = (fields b.mem (source b)).presence.getLsbD 1
  nonzero4 : ((fields a.mem (source a)).port4 = 0#64) ↔ ((fields b.mem (source b)).port4 = 0#64)
  nonzero6 : ((fields a.mem (source a)).port6 = 0#64) ↔ ((fields b.mem (source b)).port6 = 0#64)

/-- Architectural trace timing is evaluated in the deployment's fixed
public latency context for ordinary x86 RAM, register operations and
the caller's return slot. The caller publishes the result bit and output
fields and retains volatile registers privately. -/
def time (cost : Observation → Nat) (events : List Observation) : Nat := (events.map cost).sum

def requirements : Requirements where
  image := Image.x86_64
  reference := ∀ g s t trace, Entry g s → Completed s t trace →
    let f := fields s.mem (source s)
    let actual := (t.regs.rax, readEndpoint t.mem (destination s))
    actual = reference f ∧
    ∀ r ip ip6 udp udp6, DecodedLayout r f ip ip6 udp udp6 →
      (∃ pair, r.endpoints = .ok pair) → ethlibReference r = .ok actual
  abi := ∀ g s t trace, Entry g s → Completed s t trace →
    kept t = kept s ∧ t.rip = continuation s ∧ t.regs.rsp = s.regs.rsp + 8#64
  memorySafety := ∀ g s t trace, Entry g s → Completed s t trace →
    (∀ event ∈ trace, Granted g s event) ∧
    ∀ a, ¬(output s).Contains a → t.mem.read a = s.mem.read a
  termination := ∀ g s, Entry g s → ∃ t events, Completed s t events ∧ events.length ≤ 32 ∧
    (∀ other trace, Completed s other trace → other = t ∧ trace = events) ∧
    ∀ mid trace, Replay s.rip (continuation s) s trace mid → trace.length ≤ 32
  concurrency := ∀ g s t events, Entry g s → Completed s t events →
    ∀ a b, Outside s a → ∀ mid head tail,
      Replay s.rip (continuation s) s head mid →
      Replay s.rip (continuation s) mid tail t → events = head ++ tail →
      ∃ t', Replay s.rip (continuation s) {mid with mem := mid.mem.write a b} tail t' ∧ RelatedPatch t t' a b
  publicTrace := ∀ ga gb a b af bf ta tb, Entry ga a → Entry gb b → PublicEq a b →
    Completed a af ta → Completed b bf tb → ta = tb ∧ af.rip = bf.rip
  disclosure := ∀ ga gb a b af bf ta tb, Entry ga a → Entry gb b → PublicEq a b →
    reference (fields a.mem (source a)) = reference (fields b.mem (source b)) →
    Completed a af ta → Completed b bf tb → af.regs.rax = bf.regs.rax ∧
      readEndpoint af.mem (destination a) = readEndpoint bf.mem (destination b)
  timing := ∀ cost ga gb a b af bf ta tb, Entry ga a → Entry gb b → PublicEq a b →
    Completed a af ta → Completed b bf tb → time cost ta = time cost tb
  effects := ∀ g s t events, Entry g s → Completed s t events →
    kept t = kept s ∧ t.ms = none ∧ ∀ e ∈ events, Granted g s e

end Discv5.ENREndpoint.X86_64
