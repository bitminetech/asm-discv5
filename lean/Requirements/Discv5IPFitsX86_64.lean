import Models.Discv5IPFitsX86_64
import Proofs.Baseline

namespace Discv5.IPFits.X86_64

open X86 Discv5.Baseline

def Completed (s t : Cpu) (trace : List Access) : Prop :=
  Replay s.rip (returnPC s) s trace t ∧ t.rip = returnPC s

def Span (r : Region) (p : Val) (width : Nat) : Prop :=
  ∀ i < width, r.Contains (p + BitVec.ofNat 64 i)

def CodeGrant (g : Grants) (s : Cpu) (pc : Val) (width : Nat) : Prop :=
  (Span (callerCode s) pc width ∨ Span (lanCode s) pc width ∨ Span (prefixCode s) pc width) ∧
  ∀ i < width, canonical (pc + BitVec.ofNat 64 i) = true ∧ g.executable (pc + BitVec.ofNat 64 i)

def ReadGrant (g : Grants) (s : Cpu) (addr : Val) (width : Nat) : Prop :=
  (∀ i < width, (contextLoan s).Contains (addr + BitVec.ofNat 64 i) ∨
    (candidateLoan s).Contains (addr + BitVec.ofNat 64 i) ∨
    (policyLoan s).Contains (addr + BitVec.ofNat 64 i) ∨
    (tableLoan s).Contains (addr + BitVec.ofNat 64 i) ∨
    (stack s).Contains (addr + BitVec.ofNat 64 i) ∨
    (returnSlot s).Contains (addr + BitVec.ofNat 64 i)) ∧
  ∀ i < width, canonical (addr + BitVec.ofNat 64 i) = true ∧ g.readable (addr + BitVec.ofNat 64 i)

def WriteGrant (g : Grants) (s : Cpu) (addr : Val) (width : Nat) : Prop :=
  Span (stack s) addr width ∧ ∀ i < width, g.writable (addr + BitVec.ofNat 64 i)

def Granted (g : Grants) (s : Cpu) (e : Access) : Prop :=
  CodeGrant g s e.pc e.width ∧
    (∀ addr width, e.read = some (addr, width) → ReadGrant g s addr width) ∧
    (∀ addr width, e.write = some (addr, width) → WriteGrant g s addr width)

def PrivateFrame (s t : Cpu) : Prop :=
  ∀ a, ¬(stack s).Contains a → t.mem.read a = s.mem.read a

def Nonvolatile (s t : Cpu) : Prop :=
  t.regs.rbx = s.regs.rbx ∧ t.regs.rbp = s.regs.rbp ∧
  t.regs.r12 = s.regs.r12 ∧ t.regs.r13 = s.regs.r13 ∧
  t.regs.r14 = s.regs.r14 ∧ t.regs.r15 = s.regs.r15

def ambient (s : Cpu) : Cpu :=
  {s with regs := {}, rip := 0, flags := {df := s.flags.df}, mem := Mem.empty, oracle := .zero, ms := none}

def CoreFrame (s t : Cpu) : Prop := ambient t = ambient s

structure PublicEq (a b : Cpu) : Prop where
  pc : a.rip = b.rip
  sp : a.regs.rsp = b.regs.rsp
  continuation : returnPC a = returnPC b
  context : context a = context b
  stateBase : stateBase a = stateBase b
  candidateBase : candidateBase a = candidateBase b
  policy : policy a = policy b
  candidate : candidate a = candidate b
  bucket : a.regs.rdx = b.regs.rdx
  excluded : a.regs.rcx = b.regs.rcx
  slots : ∀ i < slots, slot a i = slot b i

def loans (s : Cpu) : List Region := codeLoans s ++ inputLoans s ++ [stack s]

def SeparateInvocations (a b : Cpu) : Prop :=
  (∀ loan ∈ loans a, loan.Disjoint (stack b)) ∧ (∀ loan ∈ loans b, loan.Disjoint (stack a))

def Touches (event : Access) (address : Val) : Prop :=
  (∃ i < event.width, address = event.pc + BitVec.ofNat 64 i) ∨
    (∃ p width i, event.read = some (p, width) ∧ i < width ∧ address = p + BitVec.ofNat 64 i) ∨
    (∃ p width i, event.write = some (p, width) ∧ i < width ∧ address = p + BitVec.ofNat 64 i)

def NoPeerConflict (a b : Access) : Prop :=
  ∀ p width i, a.write = some (p, width) → i < width → ¬Touches b (p + BitVec.ofNat 64 i)

def time (cost : Access → Nat) (trace : List Access) : Nat := (trace.map cost).sum

def Retirement (s t : Cpu) (trace : List Access) (n : Nat) (within : n < trace.length)
    (current next : Cpu) (op : Instr) : Prop :=
  ∃ head tail, head.length = n ∧ trace = head ++ trace[n] :: tail ∧
    Replay s.rip (returnPC s) s head current ∧ Replay s.rip (returnPC s) next tail t ∧
    current.ms = none ∧ current.rip ≠ returnPC s ∧ fetch s.rip current = some op ∧
    observe current op = trace[n] ∧ next = step op current

def LinkedInstruction (op : Instr) : Prop :=
  op ∈ instructions ∨ op ∈ Discv5.IPLAN.X86_64.instructions ∨
    op ∈ Discv5.Model.PrefixEqual.X86_64.instructions

def requirements : Requirements where
  image := Image.x86_64
  reference := ∀ g s t trace, Entry g s → Completed s t trace → t.regs.rax = result s
  abi := ∀ g s t trace, Entry g s → Completed s t trace →
    t.rip = returnPC s ∧ t.regs.rsp = s.regs.rsp + 8#64 ∧ t.ms = none ∧ Nonvolatile s t ∧ CoreFrame s t
  memorySafety := ∀ g s t trace, Entry g s → Completed s t trace →
    (∀ event ∈ trace, Granted g s event) ∧ PrivateFrame s t
  termination := ∀ g s, Entry g s → ∃ t trace, Completed s t trace ∧ trace.length ≤ 236 * slots + 100 ∧
    (∀ u other, Completed s u other → u = t ∧ other = trace) ∧
    ∀ u events, Replay s.rip (returnPC s) s events u → events.length ≤ trace.length
  concurrency := ∀ ga gb a b af bf ta tb, Entry ga a → Entry gb b → SeparateInvocations a b →
    Completed a af ta → Completed b bf tb →
    (∀ e ∈ ta, ∀ f ∈ tb, NoPeerConflict e f ∧ NoPeerConflict f e) ∧
      PrivateFrame a af ∧ PrivateFrame b bf
  publicTrace := ∀ ga gb a b af bf ta tb, Entry ga a → Entry gb b → PublicEq a b →
    Completed a af ta → Completed b bf tb → ta = tb ∧ af.rip = bf.rip
  disclosure := ∀ ga gb a b af bf ta tb, Entry ga a → Entry gb b → PublicEq a b →
    Completed a af ta → Completed b bf tb → ta = tb ∧ af.regs.rax = bf.regs.rax ∧
      PrivateFrame a af ∧ PrivateFrame b bf
  timing := ∀ cost ga gb a b af bf ta tb, Entry ga a → Entry gb b → PublicEq a b →
    Completed a af ta → Completed b bf tb → time cost ta = time cost tb
  effects := ∀ g s t trace, Entry g s → Completed s t trace →
    ∀ n (within : n < trace.length), ∃ current next op, Retirement s t trace n within current next op ∧ LinkedInstruction op

abbrev EqualStatement := Discv5.Baseline.Equal requirements

end Discv5.IPFits.X86_64
