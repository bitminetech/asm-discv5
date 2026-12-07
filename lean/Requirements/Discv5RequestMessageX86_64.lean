import Models.Discv5RequestMessageX86_64

namespace Discv5.RequestMessage.X86_64

open X86 Discv5.Baseline

def completed (s t : Cpu) (trace : List Access) : Prop :=
  Replay s.rip (continuation s) s trace t ∧ t.rip = continuation s ∧ t.ms = none

def inCode (s : Cpu) (p : Address) : Prop := ∃ r ∈ code s, r.Contains p
def inInput (s : Cpu) (p : Address) : Prop := ∃ r ∈ readRegions s, r.Contains p
def owned (s : Cpu) (p : Address) : Prop := ∃ r ∈ writeRegions s, r.Contains p

def protectedByte (s : Cpu) (p : Address) : Prop :=
  inCode s p ∨ inInput s p ∨ owned s p

def Granted (g : Authority) (s : Cpu) (e : Access) : Prop :=
  0 < e.length ∧ (∀ i < e.length, let p := e.pc + BitVec.ofNat 64 i
    inCode s p ∧ g.executable p) ∧
  (∀ a n, e.read = some (a, n) → ∀ i < n,
    let p := a + BitVec.ofNat 64 i
    (inInput s p ∨ (stack s).Contains p ∨ (nested s).Contains p ∨ (temporary s).Contains p) ∧ g.readable p) ∧
  (∀ a n, e.write = some (a, n) → ∀ i < n,
    let p := a + BitVec.ofNat 64 i
    owned s p ∧ g.writable p)

def GlobalFrame (s t : Cpu) : Prop :=
  ∀ p, ¬owned s p → t.mem.read p = s.mem.read p

def ambient (s : Cpu) : Cpu :=
  {s with regs := default, rip := 0, mem := default, flags := {df := s.flags.df}, oracle := .zero}

def saved (s t : Cpu) : Prop :=
  t.regs.rbx = s.regs.rbx ∧ t.regs.rbp = s.regs.rbp ∧
  t.regs.r12 = s.regs.r12 ∧ t.regs.r13 = s.regs.r13 ∧
  t.regs.r14 = s.regs.r14 ∧ t.regs.r15 = s.regs.r15

/-- The selected wire type, pointers, and either the sequence or the distance
list are public. The trace releases no request-ID bytes. -/
structure SamePublic (s t : Cpu) : Prop where
  rip : s.rip = t.rip
  sp : s.regs.rsp = t.regs.rsp
  scratch : scratch s = scratch t
  request : request s = request t
  link : continuation s = continuation t
  kind : requestType s = requestType t
  ping : requestType s = 1#8 → context s = context t ∧ sequence s = sequence t
  findnode : requestType s ≠ 1#8 → distances s = distances t

/-- Charge each public architectural event in the same platform context.
Physical conformance assumes equal public scheduling, address mappings,
cache and predictor state, and latency independent of the secret bytes
for all listed instructions and ordinary-RAM accesses, including REP MOVSB. -/
def cost (latency : Access → Nat) (trace : List Access) : Nat := (trace.map latency).sum

def PeerWrites (s : Cpu) (writes : List (Address × BitVec 8)) : Prop :=
  ∀ w ∈ writes, ¬protectedByte s w.1

def applyWrites (m : Mem) (changes : List (Address × BitVec 8)) : Mem :=
  changes.foldl (fun memory change => memory.write change.1 change.2) m

def resultBytes (s : Cpu) : Except EthLib.Serialization.Rlp.RlpError (List (BitVec 8)) :=
  reference (requestIdValue s) (requestType s) (sequence s) (distances s)

def outputAgrees (s t : Cpu) : Prop :=
  ∃ bytes, resultBytes s = .ok bytes ∧
    Copy.X86_64.readBytes t.mem (destination s) bytes.length = bytes

def requirements : Requirements where
  image := Image.x86_64
  reference := ∀ g s t trace, Entry g s → completed s t trace → outputAgrees s t
  abi := ∀ g s t trace, Entry g s → completed s t trace →
    t.regs.rsp = s.regs.rsp + 8#64 ∧ ambient t = ambient s ∧ saved s t
  memorySafety := ∀ g s t trace, Entry g s → completed s t trace →
    (∀ e ∈ trace, Granted g s e) ∧ GlobalFrame s t
  termination := ∀ g s, Entry g s → ∃ t trace, completed s t trace ∧ trace.length ≤ 1750 ∧
    (∀ u events, completed s u events → u = t ∧ events = trace) ∧
    (∀ u events, Replay s.rip (continuation s) s events u → events.length ≤ trace.length)
  concurrency :=
    (∀ g s t trace writes, Entry g s → completed s t trace → PeerWrites s writes →
      ∀ e ∈ trace, ∀ w ∈ writes,
        (∀ i < e.length, e.pc + BitVec.ofNat 64 i ≠ w.1) ∧
        (∀ a n, e.read = some (a, n) → ∀ i < n, a + BitVec.ofNat 64 i ≠ w.1) ∧
        (∀ a n, e.write = some (a, n) → ∀ i < n, a + BitVec.ofNat 64 i ≠ w.1)) ∧
    (∀ g s t trace writes, Entry g s → completed s t trace → PeerWrites s writes →
      Entry g {s with mem := applyWrites s.mem writes} →
      ∃ u, completed {s with mem := applyWrites s.mem writes} u trace ∧
        (∀ bytes, resultBytes s = .ok bytes →
          Copy.X86_64.readBytes u.mem (destination s) bytes.length =
            Copy.X86_64.readBytes t.mem (destination s) bytes.length) ∧
        GlobalFrame {s with mem := applyWrites s.mem writes} u)
  publicTrace := ∀ g h a b af bf x y, Entry g a → Entry h b → SamePublic a b →
    completed a af x → completed b bf y → x = y ∧ af.rip = bf.rip
  disclosure := ∀ g h a b af bf x y, Entry g a → Entry h b → SamePublic a b →
    requestIdValue a = requestIdValue b → completed a af x → completed b bf y →
    ∃ bytes, resultBytes a = .ok bytes ∧ resultBytes b = .ok bytes ∧
      Copy.X86_64.readBytes af.mem (destination a) bytes.length =
        Copy.X86_64.readBytes bf.mem (destination b) bytes.length
  timing := ∀ latency g h a b af bf x y, Entry g a → Entry h b → SamePublic a b →
    completed a af x → completed b bf y → cost latency x = cost latency y
  effects := ∀ g s t trace, Entry g s → completed s t trace →
    ambient t = ambient s ∧ ∀ e ∈ trace, inCode s e.pc

end Discv5.RequestMessage.X86_64
