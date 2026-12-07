import Models.Discv5CopyARM64
import Proofs.Baseline
import Reference.Discv5Copy

namespace Discv5.Copy.ARM64
open Arm64 Discv5.Baseline

def size (s : State) : Nat := (s.readReg64 .x2).toNat
def destination (s : State) : Addr := s.readReg64 .x0
def source (s : State) : Addr := s.readReg64 .x1
def continuation (s : State) : Addr := s.readReg64 .lr

/-- The caller owns disjoint, nonwrapping ordinary-RAM byte spans for its
stable readable source and exclusive writable destination. The mappings are
stable during the call and have no writable aliases of the source or linked
image. The selected profile permits ordinary unaligned AArch64 loads and
stores, uses little-endian data accesses, and supplies stable instruction
bytes through the first return. The caller keeps volatile clobbers private. -/
structure Entry (s : State) : Prop where
  cursor : Cursor s.pc (continuation s) s (size s)
  codeValid : Region.Valid ⟨s.pc, 48⟩
  sourceValid : Region.Valid ⟨source s, size s⟩
  outputValid : Region.Valid ⟨destination s, size s⟩
  stackAligned : s.sp.toNat % 16 = 0
  returnAligned : (continuation s).toNat % 4 = 0
  returnExecutable : s.mem.canExec (continuation s) 4 = true

def Completed (s t : State) (trace : List Observation) : Prop :=
  Replay s.pc (continuation s) s trace t ∧ t.pc = continuation s ∧ t.status = .Running

def Granted (s : State) (event : Observation) : Prop :=
  event.instruction ∈ instructions ∧
  (∀ i < 4, Within s.pc 48 (event.pc + BitVec.ofNat 64 i) ∧
    s.mem.canExec (event.pc + BitVec.ofNat 64 i) 1 = true) ∧
  (∀ a w, event.read = some (a, w) → ∀ i < w,
    Within (source s) (size s) (a + BitVec.ofNat 64 i) ∧
      s.mem.canRead (a + BitVec.ofNat 64 i) 1 = true) ∧
  (∀ a w, event.write = some (a, w) → ∀ i < w,
    Within (destination s) (size s) (a + BitVec.ofNat 64 i) ∧
      s.mem.canWrite (a + BitVec.ofNat 64 i) 1 = true)

structure PublicEq (a b : State) : Prop where
  pc : a.pc = b.pc
  dst : destination a = destination b
  src : source a = source b
  length : size a = size b
  sp : a.sp = b.sp
  ret : continuation a = continuation b

def PeerAddress (s : State) (a : Addr) : Prop :=
  ¬Within s.pc 48 a ∧ ¬Within (source s) (size s) a ∧ ¬Within (destination s) (size s) a

def PeerDisjoint (a : Addr) (event : Observation) : Prop :=
  (∀ i < 4, event.pc + BitVec.ofNat 64 i ≠ a) ∧
  (∀ p w, event.read = some (p, w) → ∀ i < w, p + BitVec.ofNat 64 i ≠ a) ∧
  (∀ p w, event.write = some (p, w) → ∀ i < w, p + BitVec.ofNat 64 i ≠ a)

/-- The deployed core and ordinary RAM must charge time according to the public
retirement and address observations under a fixed public context. In particular,
the target profile must exclude byte-value-dependent load and store latency.
The pinned machine semantics supply the instruction and memory behavior. -/
def time (cost : Observation → Nat) (trace : List Observation) : Nat := (trace.map cost).sum

def requirements : Discv5.Baseline.Requirements where
  image := arm64Image words
  reference := ∀ s t trace, Entry s → Completed s t trace →
    destination t = destination s + BitVec.ofNat 64 (size s) ∧
    readBytes t.mem (destination s) (size s) = reference (readBytes s.mem (source s) (size s))
  abi := ∀ s t trace, Entry s → Completed s t trace →
    t.pc = continuation s ∧ kept t = kept s
  memorySafety := ∀ s t trace, Entry s → Completed s t trace →
    (∀ event ∈ trace, Granted s event) ∧
    (∀ a, ¬Within (destination s) (size s) a → t.mem.cells a = s.mem.cells a) ∧
    (∀ a, t.mem.perm a = s.mem.perm a)
  termination := ∀ s, Entry s → ∃ t trace, Completed s t trace ∧
    StepsUntil (program s.pc) (fun current => current.pc = continuation s) s t ∧
    trace.length = 6 * (size s / 8) + 5 * (size s % 8) + 4 ∧
    trace.length ≤ 5 * size s + 4 ∧
    (∀ other events, Completed s other events → other = t ∧ events = trace) ∧
    ∀ other, StepsUntil (program s.pc) (fun current => current.pc = continuation s) s other →
      other.pc = continuation s → other = t
  concurrency := ∀ s t trace, Entry s → Completed s t trace → ∀ p b, PeerAddress s p →
    ∀ mid head tail, Replay s.pc (continuation s) s head mid →
      Replay s.pc (continuation s) mid tail t → trace = head ++ tail →
      Replay s.pc (continuation s) (patch mid p b) tail (patch t p b)
  publicTrace := ∀ a b af bf ta tb, Entry a → Entry b → PublicEq a b →
    Completed a af ta → Completed b bf tb → ta = tb ∧ af.pc = bf.pc
  disclosure := ∀ a b af bf ta tb, Entry a → Entry b → PublicEq a b →
    readBytes a.mem (source a) (size a) = readBytes b.mem (source b) (size b) →
    Completed a af ta → Completed b bf tb →
    readBytes af.mem (destination a) (size a) = readBytes bf.mem (destination b) (size b)
  timing := ∀ cost a b af bf ta tb, Entry a → Entry b → PublicEq a b →
    Completed a af ta → Completed b bf tb → time cost ta = time cost tb
  effects := ∀ s t trace, Entry s → Completed s t trace →
    kept t = kept s ∧ ∀ event ∈ trace, event.instruction ∈ instructions

end Discv5.Copy.ARM64
