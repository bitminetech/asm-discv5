import Models.Discv5MsgFinishX86_64

namespace Discv5.MsgFinish.X86_64

open X86 Discv5.Baseline

def Completed (s t : Cpu) (trace : List Access) : Prop :=
  Replay s.rip (continuation s) s trace t ∧ t.rip = continuation s ∧ t.ms = none

def inCode (s : Cpu) (p : Address) : Prop := ∃ region ∈ code s, region.Contains p
def protectedByte (s : Cpu) (p : Address) : Prop :=
  inCode s p ∨ (input s).Contains p ∨ (output s).Contains p ∨
    (stack s).Contains p ∨ (returnSlot s).Contains p

def Granted (g : Authority) (s : Cpu) (e : Access) : Prop :=
  0 < e.length ∧ (∀ i < e.length, let p := e.pc + BitVec.ofNat 64 i
    inCode s p ∧ g.executable p) ∧
  (∀ a n, e.read = some (a, n) → ∀ i < n,
    let p := a + BitVec.ofNat 64 i
    ((input s).Contains p ∨ (stack s).Contains p ∨ (returnSlot s).Contains p) ∧ g.readable p) ∧
  (∀ a n, e.write = some (a, n) → ∀ i < n,
    let p := a + BitVec.ofNat 64 i
    ((output s).Contains p ∨ (stack s).Contains p) ∧ g.writable p)

def GlobalFrame (s t : Cpu) : Prop :=
  ∀ a, ¬ (output s).Contains a → ¬ (stack s).Contains a → t.mem.read a = s.mem.read a

def ContextState (s : Cpu) : Cpu :=
  {s with regs := default, rip := 0, mem := default, flags := {df := s.flags.df}, oracle := .zero}

def Preserves (s t : Cpu) : Prop :=
  t.regs.rsp = s.regs.rsp + 8#64 ∧ ContextState t = ContextState s ∧
    t.regs.rbx = s.regs.rbx ∧ t.regs.rbp = s.regs.rbp ∧ t.regs.r12 = s.regs.r12 ∧
    t.regs.r13 = s.regs.r13 ∧ t.regs.r14 = s.regs.r14 ∧ t.regs.r15 = s.regs.r15

structure SamePublic (s t : Cpu) : Prop where
  rip : s.rip = t.rip
  sp : s.regs.rsp = t.regs.rsp
  scratch : scratch s = scratch t
  length : length s = length t
  link : continuation s = continuation t

/-- The address trace is public. Physical conformance requires a common public
platform context and execution and memory cost independent of the copied
values, including each REP MOVSB iteration. -/
def cost (latency : Access → Nat) (trace : List Access) : Nat := (trace.map latency).sum

def PeerWrites (s : Cpu) (writes : List (Address × BitVec 8)) : Prop :=
  ∀ w ∈ writes, ¬ protectedByte s w.1

def applyWrites (m : Mem) (changes : List (Address × BitVec 8)) : Mem :=
  changes.foldl (fun memory change => memory.write change.1 change.2) m

def requirements : Requirements where
  image := Image.x86_64
  reference := ∀ g s t trace, Entry g s → Completed s t trace →
    Copy.X86_64.readBytes t.mem (destination s) (output s).size = encoded s
  abi := ∀ g s t trace, Entry g s → Completed s t trace → Preserves s t
  memorySafety := ∀ g s t trace, Entry g s → Completed s t trace →
    (∀ e ∈ trace, Granted g s e) ∧ GlobalFrame s t
  termination := ∀ g s, Entry g s → ∃ t trace, Completed s t trace ∧ trace.length ≤ 1400 ∧
    (∀ u events, Completed s u events → u = t ∧ events = trace) ∧
    (∀ u events, Replay s.rip (continuation s) s events u → events.length ≤ trace.length)
  concurrency :=
    (∀ g s t trace writes, Entry g s → Completed s t trace → PeerWrites s writes →
      ∀ e ∈ trace, ∀ w ∈ writes,
        (∀ i < e.length, e.pc + BitVec.ofNat 64 i ≠ w.1) ∧
        (∀ a n, e.read = some (a, n) → ∀ i < n, a + BitVec.ofNat 64 i ≠ w.1) ∧
        (∀ a n, e.write = some (a, n) → ∀ i < n, a + BitVec.ofNat 64 i ≠ w.1)) ∧
    (∀ g s t trace writes, Entry g s → Completed s t trace → PeerWrites s writes →
      Entry g {s with mem := applyWrites s.mem writes} →
      ∃ u, Completed {s with mem := applyWrites s.mem writes} u trace ∧
        Copy.X86_64.readBytes u.mem (destination s) (output s).size =
          Copy.X86_64.readBytes t.mem (destination s) (output s).size ∧
        GlobalFrame {s with mem := applyWrites s.mem writes} u)
  publicTrace := ∀ g h a b af bf x y, Entry g a → Entry h b → SamePublic a b →
    Completed a af x → Completed b bf y → x = y ∧ af.rip = bf.rip
  disclosure := ∀ g h a b af bf x y, Entry g a → Entry h b → SamePublic a b →
    (kind a).truncate 8 = (kind b).truncate 8 → payload a = payload b →
    Completed a af x → Completed b bf y →
    Copy.X86_64.readBytes af.mem (destination a) (output a).size =
      Copy.X86_64.readBytes bf.mem (destination b) (output b).size
  timing := ∀ latency g h a b af bf x y, Entry g a → Entry h b → SamePublic a b →
    Completed a af x → Completed b bf y → cost latency x = cost latency y
  effects := ∀ g s t trace, Entry g s → Completed s t trace →
    ContextState t = ContextState s ∧ ∀ e ∈ trace, inCode s e.pc

end Discv5.MsgFinish.X86_64
