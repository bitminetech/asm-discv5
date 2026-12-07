import Models.Discv5OwnedKeyARM64

namespace Discv5.OwnedKey.ARM64

open Arm64 Discv5.Baseline

/-- Linked LO/REL position and bytes of the six candidate length/offset pairs. -/
def expectedMetadata : Int × List UInt8 := metadataSlice

/-- Linked position and bytes of the shared ENR key names. -/
def expectedNames : Int × List UInt8 := namesSlice

def Completed (s t : State) (trace : List Access) : Prop :=
  Replay s.pc (returnPC s) s trace t ∧ t.pc = returnPC s ∧ t.status = .Running

def Granted (s : State) (event : Access) : Prop :=
  s.mem.canExec event.pc 4 = true ∧
  (∀ i < 4, (callerCode s).Contains (event.pc + BitVec.ofNat 64 i) ∨
    (calleeCode s).Contains (event.pc + BitVec.ofNat 64 i)) ∧
  (∀ p width, event.read = some (p, width) →
    s.mem.canRead p width = true ∧ ∀ i < width,
      (input s).Contains (p + BitVec.ofNat 64 i) ∨
      (metadata s).Contains (p + BitVec.ofNat 64 i) ∨
      (names s).Contains (p + BitVec.ofNat 64 i) ∨
      (stack s).Contains (p + BitVec.ofNat 64 i)) ∧
  (∀ p width, event.write = some (p, width) →
    s.mem.canWrite p width = true ∧ ∀ i < width,
      (stack s).Contains (p + BitVec.ofNat 64 i))

def Independent (s : State) (a : Address) : Prop :=
  ∀ region ∈ [callerCode s, calleeCode s, metadata s, names s, input s, stack s],
    ¬region.Contains a

/-- ENR key names and their lengths are public. Previous frame bytes and unrelated
state may differ. The caller does not publish clobberable registers or private stack
contents and keeps the key and its code and constant mappings stable until return. -/
structure PublicEq (a b : State) : Prop where
  pc : a.pc = b.pc
  sp : a.sp = b.sp
  key : ARM64.key a = ARM64.key b
  length : keyLength a = keyLength b
  link : returnPC a = returnPC b
  bytes : ∀ i < (input a).size, keyByte a i = keyByte b i

/-- Public architectural timing under fixed public instruction and ordinary RAM
costs. The physical guarantee depends on the deployment's timing conformance
for this instruction sequence; asynchronous or speculative effects are outside
this retirement model. -/
def time (cost : Access → Nat) (trace : List Access) : Nat := (trace.map cost).sum

def requirements : Requirements where
  image := arm64Image Image.arm64
  reference := ∀ s t trace, Entry s → Completed s t trace → t.readReg64 .x0 = result s
  abi := ∀ s t trace, Entry s → Completed s t trace →
    t.pc = returnPC s ∧ t.sp = s.sp ∧ (∀ r : BitVec 5, 19 ≤ r.toNat → r.toNat ≤ 30 →
      t.readReg64 (.gpr r) = s.readReg64 (.gpr r))
  memorySafety := ∀ s t trace, Entry s → Completed s t trace →
    (∀ event ∈ trace, Granted s event) ∧
    ∀ a, ¬(stack s).Contains a → t.mem.cells a = s.mem.cells a
  termination := ∀ s, Entry s → ∃ t trace, Completed s t trace ∧ trace.length ≤ 600 ∧
    StepsUntil (program s.pc) (fun u => u.pc = returnPC s) s t ∧
    ∀ t', StepsUntil (program s.pc) (fun u => u.pc = returnPC s) s t' →
      t'.pc = returnPC s → t' = t
  concurrency := ∀ s t trace, Entry s → Completed s t trace →
    ∀ peer, Independent s peer →
    (∀ ev ∈ trace, (∀ i < 4, ev.pc + BitVec.ofNat 64 i ≠ peer) ∧
      (∀ p width, ev.read = some (p, width) → ∀ i < width, p + BitVec.ofNat 64 i ≠ peer) ∧
      (∀ p width, ev.write = some (p, width) → ∀ i < width, p + BitVec.ofNat 64 i ≠ peer)) ∧
    t.mem.cells peer = s.mem.cells peer
  publicTrace := ∀ a b af bf ta tb, Entry a → Entry b → PublicEq a b →
    Completed a af ta → Completed b bf tb → ta = tb
  disclosure := ∀ a b af bf ta tb, Entry a → Entry b → PublicEq a b →
    Completed a af ta → Completed b bf tb → af.readReg64 .x0 = bf.readReg64 .x0
  timing := ∀ cost a b af bf ta tb, Entry a → Entry b → PublicEq a b →
    Completed a af ta → Completed b bf tb → time cost ta = time cost tb
  effects := ∀ s t trace, Entry s → Completed s t trace →
    t.oracleIdx = s.oracleIdx ∧ t.trace = s.trace ∧ t.mem.perm = s.mem.perm

end Discv5.OwnedKey.ARM64
