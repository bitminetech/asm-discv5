import Models.Discv5IPLANARM64
import Proofs.Baseline

namespace Discv5.IPLAN.ARM64
open Arm64 Discv5.Baseline

def endpoint (s : State) : Addr := s.readReg64 .x0
def family (s : State) : Addr := s.mem.read64 (endpoint s + 8)
def address (s : State) : AddressBytes := addressBytes s.mem (endpoint s)
def link (s : State) : Addr := s.readReg64 .lr
def code (s : State) : Region := ⟨s.pc, 212⟩
def input (s : State) : Region := ⟨endpoint s + 8, 24⟩

/-- The target uses little-endian AArch64 ordinary memory semantics. The
caller grants stable, readable endpoint bytes and the loader grants stable
executable bytes without writable aliases. The family and address bytes are
public. Stack and continuation addresses are fixed public ABI inputs; other
register values and memory outside these grants may differ between runs. -/
structure Entry (s : State) : Prop where
  loaded : ImageLoaded s.pc s.mem
  running : s.status = .Running
  codeValid : (code s).Valid
  inputValid : (Region.mk (endpoint s) 32).Valid
  readable : s.mem.canRead (input s).base (input s).size = true
  familyValid : family s = 4#64 ∨ family s = 6#64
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
    (∀ i < w, (input s).Contains (a + BitVec.ofNat 64 i)) ∧ s.mem.canRead a w = true)

structure PublicEq (a b : State) : Prop where
  pc : a.pc = b.pc
  endpoint : endpoint a = endpoint b
  family : family a = family b
  lowerBytes : (address a).first = (address b).first
  upperBytes : (address a).last = (address b).last
  sp : a.sp = b.sp
  link : link a = link b

def patch (s : State) (a : Addr) (b : BitVec 8) : State := s.setMem (s.mem.write8 a b)

/-- Deployment supplies a fixed public latency context for the core and memory
system. Timing observes retired instructions and address events, with no
additional data-value-dependent latency in the instructions and ordinary RAM. -/
def time (cost : Observation → Nat) (trace : List Observation) : Nat := (trace.map cost).sum

def requirements : Requirements where
  image := arm64Image Image.arm64
  reference := ∀ s t trace, Entry s → Completed s t trace →
    t.readReg64 .x0 = reference (family s) (address s)
  abi := ∀ s t trace, Entry s → Completed s t trace →
    t.pc = link s ∧ kept t = kept s
  memorySafety := ∀ s t trace, Entry s → Completed s t trace →
    (∀ event ∈ trace, Granted s event) ∧ t.mem = s.mem
  termination := ∀ s, Entry s → ∃ t trace, Completed s t trace ∧ trace.length ≤ 33 ∧
    StepsUntil (program s.pc) (fun current => current.pc = link s) s t ∧
    (∀ other events, Completed s other events → other = t ∧ events = trace) ∧
    ∀ other, StepsUntil (program s.pc) (fun current => current.pc = link s) s other →
      other.pc = link s → other = t
  concurrency := ∀ s t trace, Entry s → Completed s t trace →
    ∀ peer byte, ¬(code s).Contains peer → ¬(input s).Contains peer →
    ∀ mid head tail, Replay s.pc (link s) s head mid →
      Replay s.pc (link s) mid tail t → trace = head ++ tail →
      Replay s.pc (link s) (patch mid peer byte) tail (patch t peer byte)
  publicTrace := ∀ a b af bf ta tb, Entry a → Entry b → PublicEq a b →
    Completed a af ta → Completed b bf tb → ta = tb ∧ af.pc = bf.pc
  disclosure := ∀ a b af bf ta tb, Entry a → Entry b → PublicEq a b →
    Completed a af ta → Completed b bf tb → af.readReg64 .x0 = bf.readReg64 .x0
  timing := ∀ cost a b af bf ta tb, Entry a → Entry b → PublicEq a b →
    Completed a af ta → Completed b bf tb → time cost ta = time cost tb
  effects := ∀ s t trace, Entry s → Completed s t trace →
    kept t = kept s ∧ ∀ event ∈ trace, event.instruction ∈ instructions

end Discv5.IPLAN.ARM64
