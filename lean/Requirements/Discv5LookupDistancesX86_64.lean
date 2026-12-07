import Models.Discv5LookupDistancesX86_64

namespace Discv5.LookupDistances.X86_64

open X86 Discv5.Baseline

def Completed (s t : Cpu) (trace : List Access) : Prop :=
  Replay s.rip (continuation s) s trace t ∧ t.rip = continuation s

def callerSites : List (Nat × Instr) := offsets.zip instructions

def FetchGrant (a : Authority) (s : Cpu) (pc : Address) : Prop :=
  (∃ site ∈ callerSites, pc = s.rip + BitVec.ofNat 64 site.1 ∧
    ∀ i < site.2.len, (callerCode s).Contains (pc + BitVec.ofNat 64 i) ∧ a.executable (pc + BitVec.ofNat 64 i)) ∨
  (∃ site ∈ Discv5.LogDistance.X86_64.instructionSites, pc = calleeAddress s.rip + BitVec.ofNat 64 site.1 ∧
    ∀ i < site.2.len, (calleeCode s).Contains (pc + BitVec.ofNat 64 i) ∧ a.executable (pc + BitVec.ofNat 64 i))

def ReadGrant (a : Authority) (s : Cpu) (addr : Address) (width : Nat) : Prop :=
  width = 8 ∧ ∃ r, (r = targetId s ∨ r = remoteId s ∨ r = stack s ∨ r = returnSlot s) ∧
    ∀ i < width, r.Contains (addr + BitVec.ofNat 64 i) ∧ a.readable (addr + BitVec.ofNat 64 i)

def WriteGrant (a : Authority) (s : Cpu) (addr : Address) (width : Nat) : Prop :=
  width = 8 ∧ ∀ i < width, (stack s).Contains (addr + BitVec.ofNat 64 i) ∧ a.writable (addr + BitVec.ofNat 64 i)

def Granted (a : Authority) (s : Cpu) (event : Access) : Prop :=
  FetchGrant a s event.pc ∧
  (∀ addr width, event.read = some (addr, width) → ReadGrant a s addr width) ∧
  (∀ addr width, event.write = some (addr, width) → WriteGrant a s addr width)

def targetValue (s : Cpu) : Discv5.LogDistance.NodeId :=
  Discv5.LogDistance.X86_64.readNodeId s.mem (targetId s).base

def remoteValue (s : Cpu) : Discv5.LogDistance.NodeId :=
  Discv5.LogDistance.X86_64.readNodeId s.mem (remoteId s).base

def abiRegisters (r : Regs) : Regs :=
  { rbx := r.get .rbx
    rbp := r.get .rbp
    r12 := r.get .r12
    r13 := r.get .r13
    r14 := r.get .r14
    r15 := r.get .r15 }

/-- The core ABI preserves the six nonvolatile general-purpose registers and
the caller's direction flag and ambient machine state. -/
def frameState (s : Cpu) : Cpu :=
  { s with
    regs := abiRegisters s.regs
    rip := 0
    flags := {df := s.flags.df}
    mem := Mem.empty
    oracle := .zero }

def SamePublic (s t : Cpu) : Prop :=
  s.rip = t.rip ∧ s.regs.rsp = t.regs.rsp ∧ continuation s = continuation t ∧
    (targetId s).base = (targetId t).base ∧ (remoteId s).base = (remoteId t).base ∧
    ∀ i < 4,
      Discv5.LogDistance.X86_64.idWord s.mem (targetId s).base i =
        Discv5.LogDistance.X86_64.idWord t.mem (targetId t).base i ∧
      Discv5.LogDistance.X86_64.idWord s.mem (remoteId s).base i =
        Discv5.LogDistance.X86_64.idWord t.mem (remoteId t).base i

def Protected (s : Cpu) (addr : Address) : Prop :=
  (callerCode s).Contains addr ∨ (calleeCode s).Contains addr ∨ (targetId s).Contains addr ∨
    (remoteId s).Contains addr ∨ (stack s).Contains addr ∨ (returnSlot s).Contains addr

def PeerWrites (s : Cpu) (writes : List Address) : Prop := ∀ addr ∈ writes, ¬Protected s addr

def StableLoan (s : Cpu) (other : Mem) : Prop :=
  ∀ addr, Protected s addr → other.read addr = s.mem.read addr

def CallerInstruction (i : Instr) : Prop :=
  match i.op with
  | .push .q (.reg _ _) | .pop .q (.reg _ _) => True
  | .bin .sub .q (.reg .rsp _) (.imm _) | .bin .add .q (.reg .rsp _) (.imm _) => True
  | .bin .cmp .q (.reg _ _) (.imm _) | .bin .sub .q (.reg _ _) (.reg _ _) => True
  | .bin .or .q (.reg _ _) (.reg _ _) | .un .inc .q (.reg _ _) => True
  | .lea .q .rax _ | .shift .shl .q (.reg _ _) _ => True
  | .mov .q (.reg _ _) (.reg _ _) | .mov .d (.reg _ _) (.imm _) => True
  | .jcc _ _ | .jmp (.rel _) | .call (.rel _) | .ret => True
  | _ => False

def traceCost (price : Access → Nat) (trace : List Access) : Nat := (trace.map price).sum

def result (s : Cpu) : Address × Address := (s.regs.rax, s.regs.rdx)

def requirements : Discv5.Baseline.Requirements where
  image := image
  reference := ∀ a s t trace, Entry a s → Completed s t trace → result t = reference (targetValue s) (remoteValue s)
  abi := ∀ a s t trace, Entry a s → Completed s t trace →
    t.rip = continuation s ∧ t.ms = none ∧ t.regs.rsp = s.regs.rsp + 8#64 ∧ frameState t = frameState s
  memorySafety := ∀ a s t trace, Entry a s → Completed s t trace →
    (∀ event ∈ trace, Granted a s event) ∧ ∀ addr, ¬(stack s).Contains addr → t.mem.read addr = s.mem.read addr
  termination := ∀ a s, Entry a s → ∃ t trace, Completed s t trace ∧ trace.length ≤ 103 ∧
    (∀ u other, Completed s u other → u = t ∧ other = trace) ∧
    (∀ u events, Replay s.rip (continuation s) s events u → events.length ≤ trace.length)
  concurrency :=
    (∀ a s t trace writes, Entry a s → Completed s t trace → PeerWrites s writes →
      ∀ e ∈ trace, ∃ len, (∀ j < len, e.pc + BitVec.ofNat 64 j ∉ writes) ∧
        (∀ addr width, e.read = some (addr, width) → ∀ j < width, addr + BitVec.ofNat 64 j ∉ writes) ∧
        (∀ addr width, e.write = some (addr, width) → ∀ j < width, addr + BitVec.ofNat 64 j ∉ writes) ∧
        ((∃ site ∈ callerSites, len = site.2.len ∧ e.pc = s.rip + BitVec.ofNat 64 site.1) ∨
         (∃ site ∈ Discv5.LogDistance.X86_64.instructionSites,
            len = site.2.len ∧ e.pc = calleeAddress s.rip + BitVec.ofNat 64 site.1))) ∧
    (∀ a s t trace other, Entry a s → Completed s t trace → StableLoan s other → Entry a {s with mem := other} →
      ∃ peerFinal, Completed {s with mem := other} peerFinal trace ∧
        result peerFinal = result t ∧ ∀ addr, ¬(stack s).Contains addr → peerFinal.mem.read addr = other.read addr)
  publicTrace := ∀ a b s t u v x y, Entry a s → Entry b t → SamePublic s t →
    Completed s u x → Completed t v y → x = y
  disclosure := ∀ a b s t u v x y, Entry a s → Entry b t → SamePublic s t →
    Completed s u x → Completed t v y → x = y ∧ u.rip = v.rip ∧ result u = result v
  timing := ∀ cost a b s t u v x y, Entry a s → Entry b t → SamePublic s t →
    Completed s u x → Completed t v y → traceCost cost x = traceCost cost y
  effects := (∀ i ∈ instructions, CallerInstruction i) ∧ Discv5.LogDistance.X86_64.requirements.effects

abbrev EqualStatement := Discv5.Baseline.Equal requirements

end Discv5.LookupDistances.X86_64
