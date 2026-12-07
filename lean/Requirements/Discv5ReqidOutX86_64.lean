import Models.Discv5ReqidOutX86_64

namespace Discv5.ReqidOut.X86_64

open X86 Discv5.Baseline

def Completed (s t : Cpu) (trace : List Access) : Prop :=
  Replay s.rip (continuation s) s trace t ∧ t.rip = continuation s ∧ t.ms = none

def Granted (auth : Authority) (s : Cpu) (event : Access) : Prop :=
  0 < event.length ∧
  (∀ i < event.length,
    ((callerCode s).Contains (event.pc + BitVec.ofNat 64 i) ∨
      (calleeCode s).Contains (event.pc + BitVec.ofNat 64 i)) ∧
    auth.executable (event.pc + BitVec.ofNat 64 i)) ∧
  (∀ p width, event.read = some (p, width) → ∀ i < width,
    let a := p + BitVec.ofNat 64 i
    ((input s).Contains a ∨ (lengthLoan s).Contains a ∨
      (stack s).Contains a ∨ (returnSlot s).Contains a) ∧ auth.readable a) ∧
  (∀ p width, event.write = some (p, width) → ∀ i < width,
    let a := p + BitVec.ofNat 64 i
    ((output s).Contains a ∨ (stack s).Contains a) ∧ auth.writable a)

def Independent (s : Cpu) (a : Address) : Prop :=
  ∀ r ∈ [callerCode s, calleeCode s, input s, lengthLoan s, output s, stack s, returnSlot s],
    ¬r.Contains a

/-- SysV AMD64 uses the public scratch, stack and continuation addresses and the
public ID and its public length. The caller retains responsibility for public
invocation and for keeping callee scratch-register and stack contents private. -/
structure PublicEq (a b : Cpu) : Prop where
  rip : a.rip = b.rip
  rsp : a.regs.rsp = b.regs.rsp
  scratch : X86_64.scratch a = X86_64.scratch b
  link : continuation a = continuation b
  length : X86_64.length a = X86_64.length b
  bytes : identifier a = identifier b

/-- The public retirement cost includes REP MOVSB's observed byte iterations.
The target relies on ordinary RAM, a public platform and scheduling context, and
latency conformance for the fetched instructions under that context. -/
def time (cost : Access → Nat) (trace : List Access) : Nat := (trace.map cost).sum

def requirements : Requirements where
  image := Image.x86_64
  reference := ∀ auth s t trace, Entry auth s → Completed s t trace →
    t.regs.rax = endPointer (destination s) (identifier s) ∧
    RLPBytes.X86_64.readBytes t.mem (destination s) (encoded s).length = encoded s
  abi := ∀ auth s t trace, Entry auth s → Completed s t trace →
    t.rip = continuation s ∧ t.regs.rsp = s.regs.rsp + 8#64 ∧
    t.regs.rbx = s.regs.rbx ∧ t.regs.rbp = s.regs.rbp ∧
    t.regs.r12 = s.regs.r12 ∧ t.regs.r13 = s.regs.r13 ∧
    t.regs.r14 = s.regs.r14 ∧ t.regs.r15 = s.regs.r15 ∧ t.flags.df = s.flags.df
  memorySafety := ∀ auth s t trace, Entry auth s → Completed s t trace →
    (∀ event ∈ trace, Granted auth s event) ∧
    ∀ a, ¬(output s).Contains a → ¬(stack s).Contains a → t.mem.read a = s.mem.read a
  termination := ∀ auth s, Entry auth s → ∃ t trace, Completed s t trace ∧
    trace.length ≤ 96 + (length s).toNat ∧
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
    af.regs.rax = bf.regs.rax ∧
    RLPBytes.X86_64.readBytes af.mem (destination a) (encoded a).length =
      RLPBytes.X86_64.readBytes bf.mem (destination b) (encoded b).length
  timing := ∀ cost au bu a b af bf ta tb, Entry au a → Entry bu b → PublicEq a b →
    Completed a af ta → Completed b bf tb → time cost ta = time cost tb
  effects := ∀ auth s t trace, Entry auth s → Completed s t trace →
    t.ms = none ∧ t.fsBase = s.fsBase ∧ t.gsBase = s.gsBase

end Discv5.ReqidOut.X86_64
