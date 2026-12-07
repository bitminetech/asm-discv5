import Models.Discv5ReqidOutARM64

namespace Discv5.ReqidOut.ARM64

open Arm64 Discv5.Baseline

def Completed (s t : State) (trace : List Access) : Prop :=
  Replay s.pc (returnPC s) s trace t ∧ t.pc = returnPC s ∧ t.status = .Running

def Granted (s : State) (event : Access) : Prop :=
  s.mem.canExec event.pc 4 = true ∧
  (∀ i < 4, (callerCode s).Contains (event.pc + BitVec.ofNat 64 i) ∨
    (calleeCode s).Contains (event.pc + BitVec.ofNat 64 i)) ∧
  (∀ p width, event.read = some (p, width) →
    s.mem.canRead p width = true ∧ ∀ i < width,
      (input s).Contains (p + BitVec.ofNat 64 i) ∨
      (lengthLoan s).Contains (p + BitVec.ofNat 64 i) ∨
      (stack s).Contains (p + BitVec.ofNat 64 i)) ∧
  (∀ p width, event.write = some (p, width) →
    s.mem.canWrite p width = true ∧ ∀ i < width,
      (output s).Contains (p + BitVec.ofNat 64 i) ∨
      (stack s).Contains (p + BitVec.ofNat 64 i))

/-- AAPCS64 little-endian ordinary memory. The loader supplies the bound instruction
images. The caller supplies the fixed parsed ID extent, its validated length, and the
exclusive scratch output and stack grants. Across concurrent invocations, shared
storage is read-only. Independent peers own their own write permissions and never
change these leases, executable mappings, architectural registers or the continuation. -/
def Independent (s : State) (a : Address) : Prop :=
  ∀ region ∈ [callerCode s, calleeCode s, input s, lengthLoan s, output s, stack s],
    ¬region.Contains a

/-- The ID appears verbatim in the canonical RLP result and may be disclosed together
with its length. Stack and return layout are public and callee-saved register contents,
old output and unrelated memory may vary. Callers keep clobbered registers and the
private stack within the trusted boundary and schedule the operation from public data. -/
structure PublicEq (a b : State) : Prop where
  pc : a.pc = b.pc
  sp : a.sp = b.sp
  scratch : ARM64.scratch a = ARM64.scratch b
  link : returnPC a = returnPC b
  length : ARM64.length a = ARM64.length b
  bytes : identifier a = identifier b

/-- The target timing abstraction uses fixed public fetch, control and ordinary memory
costs at their observed addresses and widths. Deployment supplies latency conformance
under its public CPU and mapping context. Timing excludes interrupts, scheduling and
microarchitectural effects outside this model. The instruction sequence assumes no DIT. -/
def time (cost : Access → Nat) (trace : List Access) : Nat := (trace.map cost).sum

def requirements : Requirements where
  image := arm64Image Image.arm64
  reference := ∀ s t trace, Entry s → Completed s t trace →
    t.readReg64 .x0 = endPointer (destination s) (identifier s) ∧
    RLPBytes.ARM64.readBytes t.mem (destination s) (encoded s).length = encoded s
  abi := ∀ s t trace, Entry s → Completed s t trace →
    t.pc = returnPC s ∧ t.sp = s.sp ∧ (∀ r : BitVec 5, 19 ≤ r.toNat → r.toNat ≤ 30 →
      t.readReg64 (.gpr r) = s.readReg64 (.gpr r))
  memorySafety := ∀ s t trace, Entry s → Completed s t trace →
    (∀ event ∈ trace, Granted s event) ∧
    ∀ a, ¬(output s).Contains a → ¬(stack s).Contains a → t.mem.cells a = s.mem.cells a
  termination := ∀ s, Entry s → ∃ t trace, Completed s t trace ∧
    trace.length ≤ 71 + 5 * (length s).toNat ∧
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
    Completed a af ta → Completed b bf tb →
    af.readReg64 .x0 = bf.readReg64 .x0 ∧
    RLPBytes.ARM64.readBytes af.mem (destination a) (encoded a).length =
      RLPBytes.ARM64.readBytes bf.mem (destination b) (encoded b).length
  timing := ∀ cost a b af bf ta tb, Entry a → Entry b → PublicEq a b →
    Completed a af ta → Completed b bf tb → time cost ta = time cost tb
  effects := ∀ s t trace, Entry s → Completed s t trace →
    t.oracleIdx = s.oracleIdx ∧ t.trace = s.trace ∧ t.mem.perm = s.mem.perm

end Discv5.ReqidOut.ARM64
