import Models.Discv5ENREndpointARM64Trace
import Proofs.Baseline
import Reference.Discv5ENREndpointEthLib

namespace Discv5.ENREndpoint.ARM64

open Arm64 Discv5.Baseline

def code (s : State) : Region := ⟨s.pc, 124⟩
def input (s : State) : Region := ⟨source s + 80#64, 48⟩
def output (s : State) : Region := ⟨destination s, 32⟩

def readEndpoint (m : Memory) (p : Addr) : Endpoint :=
  ⟨m.read64 p, m.read64 (p + 8#64), m.read64 (p + 16#64), m.read64 (p + 24#64)⟩

/-- Loader and caller grant an ordinary, stable executable image and record
input. The writable endpoint is exclusive and has no writable alias into
the record or executable bytes. The checked layout includes native alignment.
The public layout consists of the presence bits and port availability. -/
structure Entry (s : State) : Prop where
  loaded : ImageLoaded s.pc s.mem
  status : s.status = .Running
  codeValid : (code s).Valid
  inputValid : (Region.mk (source s) 128).Valid
  outputValid : (output s).Valid
  readable : s.mem.canRead (input s).base 48 = true
  writable : s.mem.canWrite (output s).base 32 = true
  separateInput : (input s).Disjoint (output s)
  separateCode : (code s).Disjoint (output s)
  stackAligned : s.sp.toNat % 16 = 0
  returnAligned : (link s).toNat % 4 = 0
  returnExecutable : s.mem.canExec (link s) 4 = true
  returnOutside : ¬(code s).Contains (link s)

def Completed (s t : State) (trace : List Observation) : Prop :=
  Replay s.pc (link s) s trace t ∧ t.pc = link s ∧ t.status = .Running

def Granted (s : State) (event : Observation) : Prop :=
  event.instruction ∈ instructions ∧
  (∀ i < 4, (code s).Contains (event.pc + BitVec.ofNat 64 i) ∧
    s.mem.canExec (event.pc + BitVec.ofNat 64 i) 1 = true) ∧
  (∀ a w, event.read = some (a, w) →
    (∀ i < w, (input s).Contains (a + BitVec.ofNat 64 i)) ∧ s.mem.canRead a w = true) ∧
  (∀ a w, event.write = some (a, w) →
    (∀ i < w, (output s).Contains (a + BitVec.ofNat 64 i)) ∧ s.mem.canWrite a w = true)

structure PublicEq (a b : State) : Prop where
  pc : a.pc = b.pc
  pointer : source a = source b
  target : destination a = destination b
  link : link a = link b
  layout4 : route4 (fields a.mem (source a)) = route4 (fields b.mem (source b))
  layout6 : route6 (fields a.mem (source a)) = route6 (fields b.mem (source b))
  specific6 : (fields a.mem (source a)).presence.getLsbD 3 = (fields b.mem (source b)).presence.getLsbD 3
  inherit4 : (fields a.mem (source a)).presence.getLsbD 1 = (fields b.mem (source b)).presence.getLsbD 1
  nonzero4 : ((fields a.mem (source a)).port4 = 0#64) ↔ ((fields b.mem (source b)).port4 = 0#64)
  nonzero6 : ((fields a.mem (source a)).port6 = 0#64) ↔ ((fields b.mem (source b)).port6 = 0#64)

def patch (s : State) (a : Addr) (value : BitVec 8) : State :=
  s.setMem (s.mem.write8 a value)

/-- The deployment profile supplies a fixed context in which these scalar
integer and ordinary-memory instructions have latency determined by their
public instruction/address trace. Only the selection bit and chosen
endpoint fields are published. The caller keeps volatile registers private. -/
def time (cost : Observation → Nat) (events : List Observation) : Nat := (events.map cost).sum

def requirements : Requirements where
  image := arm64Image instructionWords
  reference := ∀ s t trace, Entry s → Completed s t trace →
    let f := fields s.mem (source s)
    let actual := (t.readReg64 .x0, readEndpoint t.mem (destination s))
    actual = reference f ∧
    ∀ r ip ip6 udp udp6, DecodedLayout r f ip ip6 udp udp6 →
      (∃ pair, r.endpoints = .ok pair) → ethlibReference r = .ok actual
  abi := ∀ s t trace, Entry s → Completed s t trace → kept t = kept s ∧ t.pc = link s
  memorySafety := ∀ s t trace, Entry s → Completed s t trace →
    (∀ event ∈ trace, Granted s event) ∧
    (∀ a, ¬(output s).Contains a → t.mem.cells a = s.mem.cells a) ∧
    ∀ a, t.mem.perm a = s.mem.perm a
  termination := ∀ s, Entry s → ∃ t trace, Completed s t trace ∧ trace.length ≤ 23 ∧
    StepsUntil (program s.pc) (fun st => st.pc = link s) s t ∧
    (∀ other events, Completed s other events → other = t ∧ events = trace) ∧
    ∀ other, StepsUntil (program s.pc) (fun st => st.pc = link s) s other →
      other.pc = link s → other = t
  concurrency := ∀ s t trace, Entry s → Completed s t trace →
    ∀ a b, ¬(code s).Contains a → ¬(input s).Contains a → ¬(output s).Contains a →
    ∀ mid head tail, Replay s.pc (link s) s head mid →
      Replay s.pc (link s) mid tail t → trace = head ++ tail →
      Replay s.pc (link s) (patch mid a b) tail (patch t a b)
  publicTrace := ∀ a b af bf ta tb, Entry a → Entry b → PublicEq a b →
    Completed a af ta → Completed b bf tb → ta = tb ∧ af.pc = bf.pc
  disclosure := ∀ a b af bf ta tb, Entry a → Entry b → PublicEq a b →
    reference (fields a.mem (source a)) = reference (fields b.mem (source b)) →
    Completed a af ta → Completed b bf tb →
    af.readReg64 .x0 = bf.readReg64 .x0 ∧ readEndpoint af.mem (destination a) = readEndpoint bf.mem (destination b)
  timing := ∀ cost a b af bf ta tb, Entry a → Entry b → PublicEq a b →
    Completed a af ta → Completed b bf tb → time cost ta = time cost tb
  effects := ∀ s t trace, Entry s → Completed s t trace →
    kept t = kept s ∧ ∀ e ∈ trace, e.instruction ∈ instructions

end Discv5.ENREndpoint.ARM64
