import Models.Discv5ZeroARM64
import Proofs.Baseline
import Reference.Discv5Zero

namespace Discv5.Zero.ARM64

open Arm64 Discv5.Baseline

def size (s : State) : Nat := (s.readReg64 .x1).toNat
def destination (s : State) : Addr := s.readReg64 .x0
def continuation (s : State) : Addr := s.readReg64 .lr

/-- The loader grants immutable executable code. The caller owns an ordinary,
  nonwrapping writable extent and a valid aligned return address until the
  first return. Zeroing allows arbitrary initial bytes in the output. -/
structure Entry (s : State) : Prop where
  cursor : Cursor s.pc (continuation s) s (size s)
  codeValid : Region.Valid ⟨s.pc, 40⟩
  outputValid : Region.Valid ⟨destination s, size s⟩
  stackAligned : s.sp.toNat % 16 = 0
  returnAligned : (continuation s).toNat % 4 = 0
  returnExecutable : s.mem.canExec (continuation s) 4 = true

def Completed (s t : State) (trace : List Observation) : Prop :=
  Replay s.pc (continuation s) s trace t ∧ t.pc = continuation s ∧ t.status = .Running

def Granted (s : State) (event : Observation) : Prop :=
  event.instruction ∈ instructions ∧
  (∀ i < 4, Within s.pc 40 (event.pc + BitVec.ofNat 64 i) ∧
    s.mem.canExec (event.pc + BitVec.ofNat 64 i) 1 = true) ∧
  ∀ a w, event.write = some (a, w) →
    ∀ i < w, Within (destination s) (size s) (a + BitVec.ofNat 64 i) ∧
      s.mem.canWrite (a + BitVec.ofNat 64 i) 1 = true

def PublicEq (a b : State) : Prop :=
  a.pc = b.pc ∧ destination a = destination b ∧ size a = size b ∧
    a.sp = b.sp ∧ continuation a = continuation b

def PeerAddress (s : State) (a : Addr) : Prop :=
  ¬Within s.pc 40 a ∧ ¬Within (destination s) (size s) a

def PeerDisjoint (a : Addr) (event : Observation) : Prop :=
  (∀ i < 4, event.pc + BitVec.ofNat 64 i ≠ a) ∧
  ∀ p w, event.write = some (p, w) → ∀ i < w, p + BitVec.ofNat 64 i ≠ a

def requirements : Discv5.Baseline.Requirements where
  image := arm64Image words
  reference := ∀ s t trace, Entry s → Completed s t trace →
    destination t = returnPointer (destination s) (size s) ∧
    ∀ a, t.mem.read8 a = reference (fun p => s.mem.read8 p) (destination s) (size s) a
  abi := ∀ s t trace, Entry s → Completed s t trace →
    t.pc = continuation s ∧ kept t = kept s
  memorySafety := ∀ s t trace, Entry s → Completed s t trace →
    (∀ event ∈ trace, Granted s event) ∧
    (∀ a, ¬Within (destination s) (size s) a → t.mem.cells a = s.mem.cells a) ∧
    (∀ a, t.mem.perm a = s.mem.perm a)
  termination := ∀ s, Entry s → ∃ t trace, Completed s t trace ∧
    trace.length = 5 * (size s / 8) + 4 * (size s % 8) + 4 ∧ trace.length ≤ 4 * size s + 4 ∧
    ∀ other events, Completed s other events → other = t ∧ events = trace
  concurrency := ∀ s t trace, Entry s → Completed s t trace → ∀ p b, PeerAddress s p →
    (∀ event ∈ trace, PeerDisjoint p event) ∧
    ∀ middle head tail, Replay s.pc (continuation s) s head middle →
      Replay s.pc (continuation s) middle tail t →
      Replay s.pc (continuation s) (patch middle p b) tail (patch t p b)
  publicTrace := ∀ a b af bf ta tb, Entry a → Entry b → PublicEq a b →
    Completed a af ta → Completed b bf tb → ta = tb
  disclosure := ∀ a b af bf ta tb, Entry a → Entry b → PublicEq a b →
    Completed a af ta → Completed b bf tb → destination af = destination bf ∧
    af.readReg64 .x1 = bf.readReg64 .x1 ∧
    ∀ p, Within (destination a) (size a) p → af.mem.read8 p = bf.mem.read8 p
  timing := ∀ (cost : Observation → Nat) a b af bf ta tb, Entry a → Entry b → PublicEq a b →
    Completed a af ta → Completed b bf tb → (ta.map cost).sum = (tb.map cost).sum
  effects := ∀ s t trace, Entry s → Completed s t trace →
    kept t = kept s ∧ ∀ event ∈ trace, event.instruction ∈ instructions

end Discv5.Zero.ARM64
