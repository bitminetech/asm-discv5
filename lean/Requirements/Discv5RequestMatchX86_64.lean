import Models.Discv5RequestMatchX86_64

namespace Discv5.RequestMatch.X86_64

open X86 Discv5.Baseline

def resultAddress (s : Cpu) : Address :=
  ((reference (slotData s) (query s)).map (slotAddress (table s))).getD 0

def Completed (s t : Cpu) (trace : List Access) : Prop :=
  Replay s.rip (continuation s) s trace t ∧ t.rip = continuation s

def ABI (s t : Cpu) : Prop :=
  t.rip = continuation s ∧ t.regs.rsp = s.regs.rsp + 8#64 ∧
  t.regs.rbx = s.regs.rbx ∧ t.regs.rbp = s.regs.rbp ∧
  t.regs.r12 = s.regs.r12 ∧ t.regs.r13 = s.regs.r13 ∧ t.regs.r14 = s.regs.r14 ∧ t.regs.r15 = s.regs.r15 ∧
  t.ms = s.ms ∧ t.flags.df = s.flags.df ∧ t.xmm = s.xmm ∧ t.mmx = s.mmx ∧ t.mxcsr = s.mxcsr ∧
  t.fsBase = s.fsBase ∧ t.gsBase = s.gsBase ∧ t.oracle.bits = s.oracle.bits

def CodeRegion (s : Cpu) (p : Address) : Prop :=
  (callerCode s).Contains p ∨ (calleeCode s).Contains p

def ReadRegion (s : Cpu) (p : Address) : Prop :=
  (contextLoan s).Contains p ∨ (idLoan s).Contains p ∨ (endpointLoan s).Contains p ∨ (tableLoan s).Contains p ∨
  (stack s).Contains p ∨ (returnSlot s).Contains p

def Protected (s : Cpu) (p : Address) : Prop := CodeRegion s p ∨ ReadRegion s p

def Granted (a : Authority) (s : Cpu) (e : Access) : Prop :=
  (∀ i < e.length, CodeRegion s (e.pc + BitVec.ofNat 64 i) ∧ a.exec (e.pc + BitVec.ofNat 64 i)) ∧
  (∀ p w, e.read = some (p, w) → ∀ i < w,
    ReadRegion s (p + BitVec.ofNat 64 i) ∧ a.read (p + BitVec.ofNat 64 i)) ∧
  (∀ p w, e.write = some (p, w) → ∀ i < w,
    (stack s).Contains (p + BitVec.ofNat 64 i) ∧ a.write (p + BitVec.ofNat 64 i))

def StableLoan (s : Cpu) (other : Mem) : Prop :=
  ∀ p, Protected s p → other.read p = s.mem.read p

structure PublicEq (s t : Cpu) : Prop where
  pc : s.rip = t.rip
  stack : s.regs.rsp = t.regs.rsp
  link : continuation s = continuation t
  contextAddress : context s = context t
  nodeAddress : nodeId s = nodeId t
  endpointAddress : endpoint s = endpoint t
  tableAddress : table s = table t
  occupancy : ∀ i < slotCount,
    ((slotData s i).marker != 0#8) = ((slotData t i).marker != 0#8)
  kindTest : ∀ i < slotCount, ((slotData s i).marker != 0#8) = true →
    ((slotData s i).kind.zeroExtend 64 == (query s).kind) =
      ((slotData t i).kind.zeroExtend 64 == (query t).kind)
  requestTest : ∀ i < slotCount, ((slotData s i).marker != 0#8) = true →
    (slotData s i).kind.zeroExtend 64 = (query s).kind →
    ((slotData s i).requestId == (query s).requestId) =
      ((slotData t i).requestId == (query t).requestId)
  idTest : ∀ i < slotCount, ((slotData s i).marker != 0#8) = true →
    (slotData s i).kind.zeroExtend 64 = (query s).kind → (slotData s i).requestId = (query s).requestId →
    idMatch (query s) (slotData s i) = idMatch (query t) (slotData t i)
  found : reference (slotData s) (query s) = reference (slotData t) (query t)

/-- Charges the public fetch, load and store sequence under a common public
cache, translation, prediction and scheduling context. The deployment must
supply data-independent latencies for the modeled ordinary memory and integer
instructions. Branch outcomes evaluated by the scalar and ID guards, and the first matching slot, are public.
Scratch registers and stack spills stay private. -/
def cost (latency : Access → Nat) (trace : List Access) : Nat := (trace.map latency).sum

def localOperation (i : Instr) : Bool :=
  match i.op with
  | .mov .. | .movx .. | .lea .. | .bin .. | .un .. | .push .. | .pop .. |
    .jcc .. | .jmp (.rel _) | .call (.rel _) | .setcc .. | .ret => true
  | _ => false

def requirements : Requirements where
  image := Image.x86_64
  reference := ∀ a s t trace, Entry a s → Completed s t trace → t.regs.rax = resultAddress s
  abi := ∀ a s t trace, Entry a s → Completed s t trace → ABI s t
  memorySafety := ∀ a s t trace, Entry a s → Completed s t trace →
    (∀ e ∈ trace, Granted a s e) ∧ ∀ p, ¬(stack s).Contains p → t.mem.read p = s.mem.read p
  termination := ∀ a s, Entry a s → ∃ t trace, Completed s t trace ∧ trace.length ≤ 19607 ∧
    (∀ u other, Completed s u other → u = t ∧ other = trace) ∧
    (∀ u other, Replay s.rip (continuation s) s other u → other.length ≤ trace.length)
  concurrency :=
    (∀ a s t trace peer, Entry a s → Completed s t trace → ¬Protected s peer → ∀ e ∈ trace,
      (∀ i < e.length, e.pc + BitVec.ofNat 64 i ≠ peer) ∧
      (∀ p w, e.read = some (p, w) → ∀ i < w, p + BitVec.ofNat 64 i ≠ peer) ∧
      (∀ p w, e.write = some (p, w) → ∀ i < w, p + BitVec.ofNat 64 i ≠ peer)) ∧
    (∀ a s t trace other, Entry a s → Completed s t trace → StableLoan s other →
      Entry a {s with mem := other} → ∃ peerFinal, Completed {s with mem := other} peerFinal trace ∧
        peerFinal.regs.rax = t.regs.rax ∧ ∀ p, ¬(stack s).Contains p → peerFinal.mem.read p = other.read p)
  publicTrace := ∀ a b s u t v x y, Entry a s → Entry b u → PublicEq s u →
    Completed s t x → Completed u v y → x = y ∧ t.rip = v.rip
  disclosure := ∀ a b s u t v x y, Entry a s → Entry b u → PublicEq s u →
    Completed s t x → Completed u v y → t.regs.rax = v.regs.rax
  timing := ∀ latency a b s u t v x y, Entry a s → Entry b u → PublicEq s u →
    Completed s t x → Completed u v y → cost latency x = cost latency y
  effects := (∀ i ∈ instructions, localOperation i = true) ∧
    (∀ i ∈ Discv5.Model.ByteEqual.X86_64.instructions, localOperation i = true)

end Discv5.RequestMatch.X86_64
