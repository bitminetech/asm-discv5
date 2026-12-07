import Models.Discv5MsgFinishARM64

namespace Discv5.MsgFinish.ARM64

open Arm64 Discv5.Baseline

def Completed (s t : State) (trace : List Access) : Prop :=
  Replay s.pc (returnPC s) s trace t ∧ t.pc = returnPC s ∧ t.status = .Running

def inCode (s : State) (p : Address) : Prop := ∃ region ∈ code s, region.Contains p
def protectedByte (s : State) (p : Address) : Prop :=
  inCode s p ∨ (input s).Contains p ∨ (output s).Contains p ∨ (stack s).Contains p

def Granted (s : State) (e : Access) : Prop :=
  s.mem.canExec e.pc 4 = true ∧ (∀ i < 4, inCode s (e.pc + BitVec.ofNat 64 i)) ∧
  (∀ a n, e.read = some (a, n) → ∀ i < n,
    let p := a + BitVec.ofNat 64 i
    ((input s).Contains p ∨ (stack s).Contains p) ∧ s.mem.canRead p 1 = true) ∧
  (∀ a n, e.write = some (a, n) → ∀ i < n,
    let p := a + BitVec.ofNat 64 i
    ((output s).Contains p ∨ (stack s).Contains p) ∧ s.mem.canWrite p 1 = true)

def GlobalFrame (s t : State) : Prop :=
  ∀ a, ¬ (output s).Contains a → ¬ (stack s).Contains a → t.mem.cells a = s.mem.cells a

def ContextState (s : State) : State :=
  {s with pc := 0, sp := 0, regs := RegFile.empty, mem := Memory.empty, pstate := PState.zero}

def Preserves (s t : State) : Prop :=
  t.sp = s.sp ∧ ContextState t = ContextState s ∧
    ∀ r : BitVec 5, 19 ≤ r.toNat → r.toNat ≤ 30 → t.readReg64 (.gpr r) = s.readReg64 (.gpr r)

/-- Scratch and code placement, stack pointer, return PC, and payload length are public.
The byte values themselves are absent from the access trace. -/
structure SamePublic (s t : State) : Prop where
  pc : s.pc = t.pc
  sp : s.sp = t.sp
  scratch : scratch s = scratch t
  length : length s = length t
  link : returnPC s = returnPC t

/-- Timing assigns a latency to each public architectural event. Physical
conformance requires the same public scheduling, mapping, cache and predictor
state, and data-independent integer execution and ordinary-RAM latency. -/
def cost (latency : Access → Nat) (trace : List Access) : Nat := (trace.map latency).sum

def PeerWrites (s : State) (writes : List (Address × BitVec 8)) : Prop :=
  ∀ w ∈ writes, ¬ protectedByte s w.1

def applyWrites (m : Memory) (changes : List (Address × BitVec 8)) : Memory :=
  changes.foldl (fun memory change => memory.write8 change.1 change.2) m

def requirements : Requirements where
  image := arm64Image Image.arm64
  reference := ∀ s t trace, Entry s → Completed s t trace →
    Copy.ARM64.readBytes t.mem (destination s) (output s).size = encoded s
  abi := ∀ s t trace, Entry s → Completed s t trace → Preserves s t
  memorySafety := ∀ s t trace, Entry s → Completed s t trace →
    (∀ e ∈ trace, Granted s e) ∧ GlobalFrame s t ∧ t.mem.perm = s.mem.perm
  termination := ∀ s, Entry s → ∃ t trace, Completed s t trace ∧ trace.length ≤ 6500 ∧
    StepsUntil (program s.pc) (fun current => current.pc = returnPC s) s t ∧
    (∀ u events, Completed s u events → u = t ∧ events = trace) ∧
    (∀ u, StepsUntil (program s.pc) (fun current => current.pc = returnPC s) s u →
      u.pc = returnPC s → u = t)
  concurrency :=
    (∀ s t trace writes, Entry s → Completed s t trace → PeerWrites s writes →
      ∀ e ∈ trace, ∀ w ∈ writes,
        (∀ i < 4, e.pc + BitVec.ofNat 64 i ≠ w.1) ∧
        (∀ a n, e.read = some (a, n) → ∀ i < n, a + BitVec.ofNat 64 i ≠ w.1) ∧
        (∀ a n, e.write = some (a, n) → ∀ i < n, a + BitVec.ofNat 64 i ≠ w.1)) ∧
    (∀ s t trace writes, Entry s → Completed s t trace → PeerWrites s writes →
      Entry (s.setMem (applyWrites s.mem writes)) →
      ∃ u, Completed (s.setMem (applyWrites s.mem writes)) u trace ∧
        Copy.ARM64.readBytes u.mem (destination s) (output s).size =
          Copy.ARM64.readBytes t.mem (destination s) (output s).size ∧
        GlobalFrame (s.setMem (applyWrites s.mem writes)) u)
  publicTrace := ∀ a b af bf x y, Entry a → Entry b → SamePublic a b →
    Completed a af x → Completed b bf y → x = y ∧ af.pc = bf.pc
  disclosure := ∀ a b af bf x y, Entry a → Entry b → SamePublic a b →
    (kind a).truncate 8 = (kind b).truncate 8 → readPayload a = readPayload b →
    Completed a af x → Completed b bf y →
    Copy.ARM64.readBytes af.mem (destination a) (output a).size =
      Copy.ARM64.readBytes bf.mem (destination b) (output b).size
  timing := ∀ latency a b af bf x y, Entry a → Entry b → SamePublic a b →
    Completed a af x → Completed b bf y → cost latency x = cost latency y
  effects := ∀ s t trace, Entry s → Completed s t trace →
    t.trace = s.trace ∧ t.oracleIdx = s.oracleIdx ∧
      (∀ e ∈ trace, inCode s e.pc)

end Discv5.MsgFinish.ARM64
