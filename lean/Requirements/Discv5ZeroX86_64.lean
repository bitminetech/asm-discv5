import Models.Discv5ZeroX86_64
import Proofs.Baseline
import Reference.Discv5Zero

namespace Discv5.Zero.X86_64

open X86 Discv5.Baseline

def codeExtent (s : Cpu) : Region := ⟨s.rip, image.length⟩
def outputExtent (s : Cpu) : Region := ⟨s.regs.rdi, s.regs.rsi.toNat⟩
def returnSlot (s : Cpu) : Region := ⟨s.regs.rsp, 8⟩
def continuation (s : Cpu) : Val := s.mem.readSize .q s.regs.rsp

/-- The kernel models total byte memory. The executable loader supplies the
code grant, while the SysV AMD64 caller supplies a stable return-slot grant
and an exclusive, writable output grant through the first return. These are
permissions of the mapped addresses, independent of the bytes at entry. -/
structure Grants where
  executable : Val → Prop
  readable : Val → Prop
  writable : Val → Prop

structure Entry (grants : Grants) (s : Cpu) : Prop where
  loaded : ImageLoaded s.rip s.mem
  live : s.ms = none
  forward : s.flags.df = false
  codeValid : (codeExtent s).Valid
  outputValid : (outputExtent s).Valid
  returnSlotValid : (returnSlot s).Valid
  separateCode : (codeExtent s).Disjoint (outputExtent s)
  separateReturn : (returnSlot s).Disjoint (outputExtent s)
  stackAligned : s.regs.rsp.toNat % 16 = 8
  linkCanonical : canonical (continuation s) = true
  linkExecutable : grants.executable (continuation s)
  outside : ¬(codeExtent s).Contains (continuation s)
  codeGranted : ∀ a, (codeExtent s).Contains a → grants.executable a ∧ canonical a = true
  outputGranted : ∀ a, (outputExtent s).Contains a → grants.writable a ∧ canonical a = true
  returnGranted : ∀ a, (returnSlot s).Contains a → grants.readable a ∧ canonical a = true

/-- The processor returns to the trusted continuation through the original
return slot. The transition relation stops before executing that continuation. -/
def Completed (s t : Cpu) (events : List Observation) : Prop :=
  Retires s.rip (continuation s) s events t ∧ t.rip = continuation s

def Granted (grants : Grants) (s : Cpu) (event : Observation) : Prop :=
  (∀ i < event.width,
    (codeExtent s).Contains (event.fetch + BitVec.ofNat 64 i) ∧
    grants.executable (event.fetch + BitVec.ofNat 64 i)) ∧
  (∀ a width, event.read = some (a, width) →
    a = s.regs.rsp ∧ width = 8 ∧
    ∀ i < width, (returnSlot s).Contains (a + BitVec.ofNat 64 i) ∧ grants.readable (a + BitVec.ofNat 64 i)) ∧
  ∀ a, event.write = some a → (outputExtent s).Contains a ∧ grants.writable a

def PublicEq (a b : Cpu) : Prop :=
  a.rip = b.rip ∧ a.regs.rdi = b.regs.rdi ∧ a.regs.rsi = b.regs.rsi ∧
    a.regs.rsp = b.regs.rsp ∧ continuation a = continuation b

def Outside (s : Cpu) (a : Val) : Prop :=
  ¬(codeExtent s).Contains a ∧ ¬(returnSlot s).Contains a ∧ ¬(outputExtent s).Contains a

/-- A peer can access memory outside the current call's leases. This access
set excludes instruction bytes, return storage, and the exclusive output.
Ordinary thread scheduling preserves the invocation's architectural state. -/
def DisjointAccess (peer : Val) (event : Observation) : Prop :=
  (∀ i < event.width, event.fetch + BitVec.ofNat 64 i ≠ peer) ∧
    (∀ a width, event.read = some (a, width) → ∀ i < width, a + BitVec.ofNat 64 i ≠ peer) ∧
    event.write ≠ some peer

/-- The public cost profile prices the modeled repeat steps, instruction sites,
and byte addresses. Physical timing requires platform conformance to that
profile for MOV, XOR, REP STOSB and RET on the granted mappings. -/
def time (charge : Observation → Nat) (trace : List Observation) : Nat :=
  (trace.map charge).sum

/-- Initial output and unused machine values may be secret. The caller
publishes the declared return pointer and the initialized bytes, and keeps
caller-saved registers and flags within its trust boundary. -/
def requirements : Requirements where
  image := image
  reference := ∀ grants s t trace, Entry grants s → Completed s t trace →
    t.regs.rax = returnPointer s.regs.rdi s.regs.rsi.toNat ∧
    ∀ a, t.mem.read a = reference s.mem.read s.regs.rdi s.regs.rsi.toNat a
  abi := ∀ grants s t trace, Entry grants s → Completed s t trace →
    kept t = kept s ∧ t.regs.rsp = s.regs.rsp + 8 ∧ t.rip = continuation s
  memorySafety := ∀ grants s t trace, Entry grants s → Completed s t trace →
    (∀ e ∈ trace, Granted grants s e) ∧
    ∀ a, ¬(outputExtent s).Contains a → t.mem.read a = s.mem.read a
  termination := ∀ grants s, Entry grants s →
    (∃ t trace, Completed s t trace ∧ t.ms = none ∧ trace.length = s.regs.rsi.toNat + 5) ∧
    ∀ t events, Retires s.rip (continuation s) s events t →
      t.ms = none ∧ events.length ≤ s.regs.rsi.toNat + 5
  concurrency := ∀ grants s t trace, Entry grants s → Retires s.rip (continuation s) s trace t →
    ∀ peer, Outside s peer →
      (∀ e ∈ trace, DisjointAccess peer e) ∧ t.mem.read peer = s.mem.read peer
  publicTrace := ∀ ga gb a b af bf ta tb, Entry ga a → Entry gb b → PublicEq a b →
    Completed a af ta → Completed b bf tb → ta = tb
  disclosure := ∀ ga gb a b af bf ta tb, Entry ga a → Entry gb b → PublicEq a b →
    Completed a af ta → Completed b bf tb →
    af.regs.rax = bf.regs.rax ∧ ta = tb ∧
    (∀ address, (outputExtent a).Contains address → af.mem.read address = bf.mem.read address)
  timing := ∀ charge ga gb a b af bf ta tb, Entry ga a → Entry gb b → PublicEq a b →
    Completed a af ta → Completed b bf tb → time charge ta = time charge tb
  effects :=
    (∀ i ∈ instructions,
      i.op = loadCounter.op ∨ i.op = clear.op ∨ i.op = zeroBytes.op ∨ i.op = setResult.op ∨ i.op = ret.op) ∧
    ∀ grants s t trace, Entry grants s → Completed s t trace →
      t.ms = none ∧ t.fsBase = s.fsBase ∧ t.gsBase = s.gsBase

end Discv5.Zero.X86_64
