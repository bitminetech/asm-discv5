import Models.Discv5OwnedKeyX86_64

namespace Discv5.OwnedKey.X86_64

open X86 Discv5.Baseline

def expectedMetadata : Int × List UInt8 := metadataSlice
def expectedNames : Int × List UInt8 := namesSlice

def Completed (s t : Cpu) (trace : List Access) : Prop :=
  Replay s.rip (continuation s) s trace t ∧ t.rip = continuation s ∧ t.ms = none

def Granted (auth : Authority) (s : Cpu) (event : Access) : Prop :=
  0 < event.length ∧
  (∀ i < event.length,
    ((callerCode s).Contains (event.pc + BitVec.ofNat 64 i) ∨
      (calleeCode s).Contains (event.pc + BitVec.ofNat 64 i)) ∧
    auth.exec (event.pc + BitVec.ofNat 64 i)) ∧
  (∀ p width, event.read = some (p, width) → ∀ i < width,
    let a := p + BitVec.ofNat 64 i
    ((input s).Contains a ∨ (metadata s).Contains a ∨ (names s).Contains a ∨
      (stack s).Contains a ∨ (returnSlot s).Contains a) ∧ auth.read a) ∧
  (∀ p width, event.write = some (p, width) → ∀ i < width,
    let a := p + BitVec.ofNat 64 i
    (stack s).Contains a ∧ auth.write a)

def Independent (s : Cpu) (a : Address) : Prop :=
  ∀ r ∈ [callerCode s, calleeCode s, input s, metadata s, names s, stack s, returnSlot s],
    ¬r.Contains a

/-- SysV AMD64 execution discloses the public ENR key and its length. The fixed
constant tables, stack and continuation have public addresses. The caller keeps
scratch-register and stack contents private. -/
structure PublicEq (a b : Cpu) : Prop where
  rip : a.rip = b.rip
  rsp : a.regs.rsp = b.regs.rsp
  key : X86_64.key a = X86_64.key b
  link : continuation a = continuation b
  length : keyLength a = keyLength b
  bytes : ∀ i < (input a).size, keyByte a i = keyByte b i

/-- Fixed public fetch, scalar and RAM costs in the target's architectural timing
model. Deployment maintains public scheduling and mappings and supplies physical
latency conformance; no architectural timing extension is assumed. -/
def time (cost : Access → Nat) (trace : List Access) : Nat := (trace.map cost).sum

def requirements : Requirements where
  image := Image.x86_64
  reference := ∀ auth s t trace, Entry auth s → Completed s t trace →
    t.regs.rax = result s
  abi := ∀ auth s t trace, Entry auth s → Completed s t trace →
    t.rip = continuation s ∧ t.regs.rsp = s.regs.rsp + 8#64 ∧
    t.regs.rbx = s.regs.rbx ∧ t.regs.rbp = s.regs.rbp ∧
    t.regs.r12 = s.regs.r12 ∧ t.regs.r13 = s.regs.r13 ∧
    t.regs.r14 = s.regs.r14 ∧ t.regs.r15 = s.regs.r15 ∧ t.flags.df = s.flags.df
  memorySafety := ∀ auth s t trace, Entry auth s → Completed s t trace →
    (∀ event ∈ trace, Granted auth s event) ∧
    ∀ a, ¬(stack s).Contains a → t.mem.read a = s.mem.read a
  termination := ∀ auth s, Entry auth s → ∃ t trace, Completed s t trace ∧
    trace.length ≤ 650 ∧
    ∀ t' obs, Completed s t' obs → t' = t ∧ obs = trace
  concurrency := ∀ auth s t trace, Entry auth s → Completed s t trace →
    ∀ peer, Independent s peer →
    (∀ ev ∈ trace, (∀ i < ev.length, ev.pc + BitVec.ofNat 64 i ≠ peer) ∧
      (∀ p width, ev.read = some (p, width) → ∀ i < width, p + BitVec.ofNat 64 i ≠ peer) ∧
      (∀ p width, ev.write = some (p, width) → ∀ i < width, p + BitVec.ofNat 64 i ≠ peer)) ∧
    t.mem.read peer = s.mem.read peer
  publicTrace := ∀ au bu a b af bf ta tb, Entry au a → Entry bu b → PublicEq a b →
    Completed a af ta → Completed b bf tb → ta = tb
  disclosure := ∀ au bu a b af bf ta tb, Entry au a → Entry bu b → PublicEq a b →
    Completed a af ta → Completed b bf tb →
    af.regs.rax = bf.regs.rax
  timing := ∀ cost au bu a b af bf ta tb, Entry au a → Entry bu b → PublicEq a b →
    Completed a af ta → Completed b bf tb → time cost ta = time cost tb
  effects := ∀ auth s t trace, Entry auth s → Completed s t trace →
    t.ms = none ∧ t.fsBase = s.fsBase ∧ t.gsBase = s.gsBase

end Discv5.OwnedKey.X86_64
