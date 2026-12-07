import Models.Discv5BucketX86_64

namespace Discv5.Bucket.X86_64

open X86 Discv5.Baseline

def Completed (s t : Cpu) (trace : List Access) : Prop :=
  Replay s.rip (continuation s) s trace t ∧ t.rip = continuation s

def callerSites : List (Nat × Instr) := offsets.zip instructions

def FetchGrant (a : Authority) (s : Cpu) (pc : Address) : Prop :=
  (∃ site ∈ callerSites, pc = s.rip + BitVec.ofNat 64 site.1 ∧
    ∀ i < site.2.len, (callerCode s).Contains (pc + BitVec.ofNat 64 i) ∧ a.executable (pc + BitVec.ofNat 64 i)) ∨
  (∃ site ∈ Discv5.LogDistance.X86_64.instructionSites, pc = target s.rip + BitVec.ofNat 64 site.1 ∧
    ∀ i < site.2.len, (calleeCode s).Contains (pc + BitVec.ofNat 64 i) ∧ a.executable (pc + BitVec.ofNat 64 i))

def ReadGrant (a : Authority) (s : Cpu) (addr : Address) (width : Nat) : Prop :=
  width = 8 ∧
  ∃ r, (r = localId s ∨ r = candidateId s ∨ r = stack s ∨ r = returnSlot s) ∧
    ∀ i < width, r.Contains (addr + BitVec.ofNat 64 i) ∧ a.readable (addr + BitVec.ofNat 64 i)

def WriteGrant (a : Authority) (s : Cpu) (addr : Address) (width : Nat) : Prop :=
  width = 8 ∧ ∀ i < width, (stack s).Contains (addr + BitVec.ofNat 64 i) ∧ a.writable (addr + BitVec.ofNat 64 i)

def Granted (a : Authority) (s : Cpu) (event : Access) : Prop :=
  FetchGrant a s event.pc ∧
  (∀ addr width, event.read = some (addr, width) → ReadGrant a s addr width) ∧
  (∀ addr width, event.write = some (addr, width) → WriteGrant a s addr width)

def localValue (s : Cpu) : Discv5.LogDistance.NodeId :=
  Discv5.LogDistance.X86_64.readNodeId s.mem (localId s).base

def candidateValue (s : Cpu) : Discv5.LogDistance.NodeId :=
  Discv5.LogDistance.X86_64.readNodeId s.mem (candidateId s).base

def frameState (s : Cpu) : Cpu :=
  { s with
    regs := {s.regs with rax := 0, rcx := 0, rdx := 0, rdi := 0, rsp := 0}
    rip := 0
    flags := {df := s.flags.df}
    mem := Mem.empty
    oracle := .zero }

/-- The caller keeps both ID loans readable and public. It keeps the saves
and originally unspecified registers private. The stack location and the
return address are public, including the return word reached via RSP. -/
def SamePublic (s t : Cpu) : Prop :=
  s.rip = t.rip ∧ s.regs.rsp = t.regs.rsp ∧ continuation s = continuation t ∧
  (localId s).base = (localId t).base ∧ (candidateId s).base = (candidateId t).base ∧
    ∀ i < 4,
      Discv5.LogDistance.X86_64.idWord s.mem (localId s).base i =
        Discv5.LogDistance.X86_64.idWord t.mem (localId t).base i ∧
      Discv5.LogDistance.X86_64.idWord s.mem (candidateId s).base i =
        Discv5.LogDistance.X86_64.idWord t.mem (candidateId t).base i

def Protected (s : Cpu) (addr : Address) : Prop :=
  (callerCode s).Contains addr ∨ (calleeCode s).Contains addr ∨ (localId s).Contains addr ∨
    (candidateId s).Contains addr ∨ (stack s).Contains addr ∨ (returnSlot s).Contains addr

def PeerWrites (s : Cpu) (writes : List Address) : Prop := ∀ addr ∈ writes, ¬Protected s addr

def StableLoan (s : Cpu) (other : Mem) : Prop :=
  ∀ addr, Protected s addr → other.read addr = s.mem.read addr

def CallerInstruction (i : Instr) : Prop :=
  match i.op with
  | .push .q (.reg _ _) | .pop .q (.reg _ _) => True
  | .bin .sub .q (.reg .rsp _) (.imm _) | .bin .add .q (.reg .rsp _) (.imm _) => True
  | .bin .add .q (.reg .rdi _) (.imm _) | .bin .sub .q (.reg .rax _) (.imm _) => True
  | .bin .xor .d (.reg .rcx _) (.reg .rcx _) | .cmov .be .q .rax (.reg .rcx _) => True
  | .call (.rel _) | .ret => True
  | _ => False

/-- The timing result prices the public sites and data addresses. The deployment
establishes public cache, address-translation, predictor, and scheduling state
and that the latency of saving private register values is value-independent. -/
def traceCost (price : Access → Nat) (trace : List Access) : Nat := (trace.map price).sum

def requirements : Discv5.Baseline.Requirements where
  image := image
  reference := ∀ a s t trace, Entry a s → Completed s t trace →
    t.regs.rax = BitVec.ofNat 64 (reference (localValue s) (candidateValue s))
  abi := ∀ a s t trace, Entry a s → Completed s t trace →
    t.rip = continuation s ∧ t.ms = none ∧ t.regs.rsp = s.regs.rsp + 8#64 ∧ frameState t = frameState s
  memorySafety := ∀ a s t trace, Entry a s → Completed s t trace →
    (∀ event ∈ trace, Granted a s event) ∧ ∀ addr, ¬(stack s).Contains addr → t.mem.read addr = s.mem.read addr
  termination := ∀ a s, Entry a s → ∃ t trace, Completed s t trace ∧ trace.length ≤ 60 ∧
    (∀ u other, Completed s u other → u = t ∧ other = trace) ∧
    (∀ u events, Replay s.rip (continuation s) s events u → events.length ≤ trace.length)
  concurrency :=
    (∀ a s t trace writes, Entry a s → Completed s t trace → PeerWrites s writes →
      ∀ e ∈ trace, ∃ len, (∀ j < len, e.pc + BitVec.ofNat 64 j ∉ writes) ∧
        (∀ addr width, e.read = some (addr, width) → ∀ j < width, addr + BitVec.ofNat 64 j ∉ writes) ∧
        (∀ addr width, e.write = some (addr, width) → ∀ j < width, addr + BitVec.ofNat 64 j ∉ writes) ∧
        ((∃ site ∈ callerSites, len = site.2.len ∧ e.pc = s.rip + BitVec.ofNat 64 site.1) ∨
         (∃ site ∈ Discv5.LogDistance.X86_64.instructionSites,
            len = site.2.len ∧ e.pc = target s.rip + BitVec.ofNat 64 site.1))) ∧
    (∀ a s t trace other, Entry a s → Completed s t trace → StableLoan s other → Entry a {s with mem := other} →
      ∃ peerFinal, Completed {s with mem := other} peerFinal trace ∧
        peerFinal.regs.rax = t.regs.rax ∧ ∀ addr, ¬(stack s).Contains addr → peerFinal.mem.read addr = other.read addr)
  publicTrace := ∀ a b s t u v x y, Entry a s → Entry b t → SamePublic s t →
    Completed s u x → Completed t v y → x = y
  disclosure := ∀ a b s t u v x y, Entry a s → Entry b t → SamePublic s t →
    Completed s u x → Completed t v y → x = y ∧ u.rip = v.rip ∧ u.regs.rax = v.regs.rax
  timing := ∀ cost a b s t u v x y, Entry a s → Entry b t → SamePublic s t →
    Completed s u x → Completed t v y → traceCost cost x = traceCost cost y
  effects := (∀ i ∈ instructions, CallerInstruction i) ∧ Discv5.LogDistance.X86_64.requirements.effects

abbrev EqualStatement := Discv5.Baseline.Equal requirements

end Discv5.Bucket.X86_64
