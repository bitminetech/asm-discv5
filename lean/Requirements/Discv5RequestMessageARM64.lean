import Models.Discv5RequestMessageARM64

namespace Discv5.RequestMessage.ARM64

open Arm64 Discv5.Baseline

def completed (s t : State) (trace : List Access) : Prop :=
  Replay s.pc (returnPC s) s trace t ∧ t.pc = returnPC s ∧ t.status = .Running

def inCode (s : State) (p : Address) : Prop := ∃ region ∈ code s, region.Contains p

def inInput (s : State) (p : Address) : Prop :=
  (requestLoan s).Contains p ∨ (stateLoan s).Contains p ∨ (sequenceLoan s).Contains p

def inFrame (s : State) (p : Address) : Prop :=
  (stack s).Contains p ∨ (nested s).Contains p

def owned (s : State) (p : Address) : Prop :=
  (stack s).Contains p ∨ (nested s).Contains p ∨ (temporary s).Contains p ∨ (output s).Contains p

def protectedByte (s : State) (p : Address) : Prop :=
  inCode s p ∨ inInput s p ∨ owned s p

def Granted (s : State) (e : Access) : Prop :=
  s.mem.canExec e.pc 4 = true ∧ (∀ i < 4, inCode s (e.pc + BitVec.ofNat 64 i)) ∧
  (∀ a n, e.read = some (a, n) → ∀ i < n,
    let p := a + BitVec.ofNat 64 i
    (inInput s p ∨ inFrame s p ∨ (temporary s).Contains p) ∧ s.mem.canRead p 1 = true) ∧
  (∀ a n, e.write = some (a, n) → ∀ i < n,
    let p := a + BitVec.ofNat 64 i
    owned s p ∧ s.mem.canWrite p 1 = true)

def GlobalFrame (s t : State) : Prop :=
  ∀ a, ¬ owned s a → t.mem.cells a = s.mem.cells a

def ambient (s : State) : State :=
  {s with pc := 0, sp := 0, regs := RegFile.empty, mem := Memory.empty, pstate := PState.zero}

def Nonvolatile (s t : State) : Prop :=
  ∀ r : BitVec 5, 19 ≤ r.toNat → r.toNat ≤ 30 →
    t.readReg64 (.gpr r) = s.readReg64 (.gpr r)

/-- Both branches disclose their wire type and scalar encoding schedule.
The PING context, its sequence, and the FINDNODE distance list are public
on their respective branches. The request ID is independent of the trace. -/
structure SamePublic (s t : State) : Prop where
  pc : s.pc = t.pc
  sp : s.sp = t.sp
  scratch : scratch s = scratch t
  request : request s = request t
  link : returnPC s = returnPC t
  kind : requestType s = requestType t
  ping : requestType s = 1#8 → context s = context t ∧ sequence s = sequence t
  findnode : requestType s ≠ 1#8 → distances s = distances t

/-- The architectural timing model assigns costs to public events. Physical
conformance assumes the same public scheduling, mapping, cache and predictor
state, data-independent integer execution, and ordinary-RAM latency. -/
def cost (latency : Access → Nat) (trace : List Access) : Nat := (trace.map latency).sum

def PeerWrites (s : State) (writes : List (Address × BitVec 8)) : Prop :=
  ∀ w ∈ writes, ¬ protectedByte s w.1

def applyWrites (m : Memory) (changes : List (Address × BitVec 8)) : Memory :=
  changes.foldl (fun memory change => memory.write8 change.1 change.2) m

def resultBytes (s : State) : Except EthLib.Serialization.Rlp.RlpError (List (BitVec 8)) :=
  reference (requestIdValue s) (requestType s) (sequence s) (distances s)

def outputAgrees (s t : State) : Prop :=
  ∃ bytes, resultBytes s = .ok bytes ∧
    Discv5.Copy.ARM64.readBytes t.mem (destination s) bytes.length = bytes

def requirements : Requirements where
  image := arm64Image Image.arm64
  reference := ∀ s t trace, Entry s → completed s t trace → outputAgrees s t
  abi := ∀ s t trace, Entry s → completed s t trace →
    t.sp = s.sp ∧ ambient t = ambient s ∧ Nonvolatile s t
  memorySafety := ∀ s t trace, Entry s → completed s t trace →
    (∀ e ∈ trace, Granted s e) ∧ GlobalFrame s t ∧ t.mem.perm = s.mem.perm
  termination := ∀ s, Entry s → ∃ t trace, completed s t trace ∧ trace.length ≤ 6800 ∧
    StepsUntil (program s.pc) (fun current => current.pc = returnPC s) s t ∧
    (∀ u events, completed s u events → u = t ∧ events = trace) ∧
    (∀ u, StepsUntil (program s.pc) (fun current => current.pc = returnPC s) s u →
      u.pc = returnPC s → u = t)
  concurrency :=
    (∀ s t trace writes, Entry s → completed s t trace → PeerWrites s writes →
      ∀ e ∈ trace, ∀ w ∈ writes,
        (∀ i < 4, e.pc + BitVec.ofNat 64 i ≠ w.1) ∧
        (∀ a n, e.read = some (a, n) → ∀ i < n, a + BitVec.ofNat 64 i ≠ w.1) ∧
        (∀ a n, e.write = some (a, n) → ∀ i < n, a + BitVec.ofNat 64 i ≠ w.1)) ∧
    (∀ s t trace writes, Entry s → completed s t trace → PeerWrites s writes →
      Entry (s.setMem (applyWrites s.mem writes)) →
      ∃ u, completed (s.setMem (applyWrites s.mem writes)) u trace ∧
        (∀ bytes, resultBytes s = .ok bytes →
          Discv5.Copy.ARM64.readBytes u.mem (destination s) bytes.length =
            Discv5.Copy.ARM64.readBytes t.mem (destination s) bytes.length) ∧
        GlobalFrame (s.setMem (applyWrites s.mem writes)) u)
  publicTrace := ∀ a b af bf x y, Entry a → Entry b → SamePublic a b →
    completed a af x → completed b bf y → x = y ∧ af.pc = bf.pc
  disclosure := ∀ a b af bf x y, Entry a → Entry b → SamePublic a b →
    requestIdValue a = requestIdValue b → completed a af x → completed b bf y →
    ∃ bytes, resultBytes a = .ok bytes ∧ resultBytes b = .ok bytes ∧
      Discv5.Copy.ARM64.readBytes af.mem (destination a) bytes.length =
        Discv5.Copy.ARM64.readBytes bf.mem (destination b) bytes.length
  timing := ∀ latency a b af bf x y, Entry a → Entry b → SamePublic a b →
    completed a af x → completed b bf y → cost latency x = cost latency y
  effects := ∀ s t trace, Entry s → completed s t trace →
    t.trace = s.trace ∧ t.oracleIdx = s.oracleIdx ∧ ∀ e ∈ trace, inCode s e.pc

end Discv5.RequestMessage.ARM64
