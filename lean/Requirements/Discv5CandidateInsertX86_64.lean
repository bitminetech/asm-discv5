import Models.Discv5CandidateInsertX86_64Public

namespace Discv5.CandidateInsert.X86_64
open X86 Discv5.Baseline

def Completed (s t : Cpu) (trace : List Access) : Prop :=
  NativeTrace s.rip (continuation s) s trace t ∧ t.rip = continuation s

def Returned (s t : Cpu) : Prop :=
  t.regs.rax = (if (result s).1 then 1#64 else 0#64) ∧ active s t = (result s).2 ∧
    (t.regs.rax = 0#64 → ∀ p, (lookupLoan s).Contains p → t.mem.read p = s.mem.read p)

def OutsideWrites (s t : Cpu) : Prop :=
  ∀ p, ¬(stack s).Contains p → ¬(tableLoan s).Contains p → t.mem.read p = s.mem.read p

def Protected (s : Cpu) (p : Address) : Prop :=
  (∃ r ∈ code s.rip, r.Contains p) ∨ (contextLoan s).Contains p ∨ (localLoan s).Contains p ∨
    (nodeLoan s).Contains p ∨ (lookupLoan s).Contains p ∨ (stack s).Contains p ∨ (returnSlot s).Contains p

def Agreement (s t : Cpu) : Prop := ∀ p, Protected s p → s.mem.read p = t.mem.read p

def Footprint (trace : List Access) (p : Address) : Prop :=
  ∃ e ∈ trace, (∃ i < e.length, p = e.pc + BitVec.ofNat 64 i) ∨
    (∃ addr n, e.read = some (addr,n) ∧ ∃ i < n, p = addr + BitVec.ofNat 64 i) ∨
    (∃ addr n, e.write = some (addr,n) ∧ ∃ i < n, p = addr + BitVec.ofNat 64 i)

def cost (latency : Access → Nat) (trace : List Access) : Nat := (trace.map latency).sum

def requirements : Requirements where
  image := image
  reference := ∀ a s t trace, Entry a s → Completed s t trace → Returned s t
  abi := ∀ a s t trace, Entry a s → Completed s t trace →
    t.rip = continuation s ∧ t.regs.rsp = s.regs.rsp + 8#64 ∧ t.ms = none ∧
      Discv5.Requirements.ByteEqual.X86_64.SavedRegisters s t
  memorySafety := ∀ a s t trace, Entry a s → Completed s t trace →
    (∀ e ∈ trace, EventGranted a s e) ∧ OutsideWrites s t
  termination := ∀ a s, Entry a s →
    (∃ t trace, Completed s t trace ∧ trace.length ≤ 10000 ∧ NativeRun s.rip (continuation s) s trace.length t ∧
      (∀ n u, NativeRun s.rip (continuation s) s n u → ∃ k, NativeRun s.rip (continuation s) u k t ∧ n + k = trace.length) ∧
      (∀ n u, NativeRun s.rip (continuation s) s n u → n < trace.length → ∃ v, NativeStep s.rip u v) ∧
      (∀ u other, Completed s u other → u = t ∧ other = trace)) ∧
    ∀ u path, NativeTrace s.rip (continuation s) s path u → path.length ≤ 10000
  concurrency := (∀ a s t trace, Entry a s → Completed s t trace → ∀ p, Footprint trace p → Protected s p) ∧
    ∀ a b s t u trace, Entry a s → Entry b t → SamePublic s t → Agreement s t → Completed s u trace →
      ∃ v, Completed t v trace ∧ Returned t v ∧ OutsideWrites t v
  publicTrace := ∀ a b s t u v x y, Entry a s → Entry b t → SamePublic s t → Completed s u x → Completed t v y → x = y
  disclosure := ∀ a b s t u v x y, Entry a s → Entry b t → SamePublic s t → Completed s u x → Completed t v y →
    x = y ∧ u.regs.rax = v.regs.rax ∧ OutsideWrites s u ∧ OutsideWrites t v
  timing := ∀ latency a b s t u v x y, Entry a s → Entry b t → SamePublic s t → Completed s u x → Completed t v y →
    cost latency x = cost latency y
  effects := ∀ a s t trace, Entry a s → Completed s t trace →
    OutsideWrites s t ∧ Discv5.CandidateFind.X86_64.ambient t = Discv5.CandidateFind.X86_64.ambient s

end Discv5.CandidateInsert.X86_64
