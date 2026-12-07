import Models.Discv5ShellEndpointARM64Image
import Requirements.Discv5ShellSockaddrARM64
import Reference.Discv5ShellEndpoint
import Proofs.Discv5ENREndpointARM64Steps

namespace Discv5.ShellEndpoint.ARM64

open Arm64 Discv5.Baseline
open Discv5.ShellSockaddr.ARM64 (Observation Within Span SameCells observe)
open Discv5.ENREndpoint (Endpoint)

def input (s : State) : Address := s.readReg64 .x0
def output (s : State) : Address := s.readReg64 .x1
def continuation (s : State) : Address := s.readReg64 .lr

def family (profile : Profile) (s : State) : BitVec 16 :=
  if profile = .macos then (s.mem.read8 (input s + 1#64)).zeroExtend 16 else s.mem.read16 (input s)

def familyTag (profile : Profile) (s : State) : BitVec 16 :=
  if family profile s = 2#16 then 2
  else if family profile s = (inet6 profile).zeroExtend 16 then 10 else 0

def fields (profile : Profile) (s : State) : Sockaddr :=
  ⟨familyTag profile s, UInt8.ofBitVec (s.mem.read8 (input s + 2#64)),
    UInt8.ofBitVec (s.mem.read8 (input s + 3#64)), s.mem.read32 (input s + 4#64),
    s.mem.read64 (input s + 8#64), s.mem.read64 (input s + 16#64)⟩

def lowPrefix (s : State) : Bool :=
  (s.mem.read64 (input s + 8#64) ||| (s.mem.read16 (input s + 16#64)).zeroExtend 64) == 0#64

def mappedTag (s : State) : Bool := s.mem.read16 (input s + 18#64) == 65535#16

def readEndpoint (m : Memory) (atAddr : Address) : Endpoint :=
  ⟨m.read64 atAddr, m.read64 (atAddr + 8#64), m.read64 (atAddr + 16#64), m.read64 (atAddr + 24#64)⟩

structure Entry (profile : Profile) (s : State) : Prop where
  imageLoaded : ImageLoaded profile s.pc s.mem
  running : s.status = .Running
  codeValid : Region.Valid ⟨s.pc, 136⟩
  inputValid : Region.Valid ⟨input s, 24⟩
  outputValid : Region.Valid ⟨output s, 32⟩
  inputRead : s.mem.canRead (input s) 24 = true
  outputWrite : s.mem.canWrite (output s) 32 = true
  inputApart : ∀ a, Within (input s) 24 a → ¬ Within (output s) 32 a
  codeApart : ∀ a, Within s.pc 136 a → ¬ Within (output s) 32 a
  returnOutside : ¬ Within s.pc 136 (continuation s)
  returnAligned : (continuation s).toNat % 4 = 0
  returnExecutable : s.mem.canExec (continuation s) 4 = true
  stackAligned : s.sp.toNat % 16 = 0

inductive Completed (profile : Profile) (base stop : Address) : State → List Observation → State → Prop
  | returned {s : State} (atReturn : s.pc = stop) : Completed profile base stop s [] s
  | next {s t : State} {trace : List Observation} {ins : Instr}
      (live : s.status = .Running) (inside : s.pc ≠ stop)
      (fetch : (program profile base).fetchMem s.mem s.pc = some ins)
      (rest : Completed profile base stop ((program profile base).evalInst ins s) trace t) :
      Completed profile base stop s (observe ins s :: trace) t

def Result (profile : Profile) (s t : State) : Prop :=
  let expected := Discv5.ShellEndpoint.reference (fields profile s)
  t.readReg64 .x0 = expected.1 ∧ readEndpoint t.mem (output s) = expected.2

structure SamePublic (profile : Profile) (s u : State) : Prop where
  code : s.pc = u.pc
  source : input s = input u
  target : output s = output u
  link : continuation s = continuation u
  tag : familyTag profile s = familyTag profile u
  prefixEq : familyTag profile s = 10#16 → lowPrefix s = lowPrefix u
  marker : familyTag profile s = 10#16 → lowPrefix s = true → mappedTag s = mappedTag u

def Leased (s u : State) : Prop :=
  SameCells s.mem u.mem s.pc 136 ∧ SameCells s.mem u.mem (input s) 24 ∧
    SameCells s.mem u.mem (output s) 32

def Granted (s : State) (event : Observation) : Prop :=
  Span s.pc 136 event.pc 4 ∧ s.mem.canExec event.pc 4 = true ∧
  (∀ a n, event.read = some (a,n) → Span (input s) 24 a n ∧ s.mem.canRead a n = true) ∧
  (∀ a n, event.write = some (a,n) → Span (output s) 32 a n ∧ s.mem.canWrite a n = true)

def Frame (s t : State) : Prop := Discv5.ENREndpoint.ARM64.Frame (output s) s.mem t.mem

def Preserved (s t : State) : Prop :=
  t.status = .Running ∧ t.pc = continuation s ∧ t.sp = s.sp ∧
    ∀ r : BitVec 5, r ≠ 0 → r ≠ 9 → r ≠ 10 → r ≠ 11 → r ≠ 12 → r ≠ 13 →
      t.regs.read r = s.regs.read r

def EnvironmentalFrame (s t : State) : Prop :=
  {t with pc := 0, regs := RegFile.empty, pstate := PState.zero, mem := Memory.empty} =
  {s with pc := 0, regs := RegFile.empty, pstate := PState.zero, mem := Memory.empty}

def requirements (profile : Profile) : Requirements where
  image := image profile
  reference := ∀ s t trace, Entry profile s → Completed profile s.pc (continuation s) s trace t → Result profile s t
  abi := ∀ s t trace, Entry profile s → Completed profile s.pc (continuation s) s trace t → Preserved s t
  memorySafety := ∀ s t trace, Entry profile s → Completed profile s.pc (continuation s) s trace t →
    (∀ e ∈ trace, Granted s e) ∧ Frame s t
  termination := ∀ s, Entry profile s → ∃ t trace,
    Completed profile s.pc (continuation s) s trace t ∧ trace.length ≤ 26 ∧
      ∀ u other, Completed profile s.pc (continuation s) s other u → u = t ∧ other = trace
  concurrency := ∀ s u t trace, Entry profile s → Entry profile u → SamePublic profile s u → Leased s u →
    Completed profile s.pc (continuation s) s trace t → ∃ v,
      Completed profile u.pc (continuation u) u trace v ∧ Result profile u v ∧ Frame u v ∧
      readEndpoint t.mem (output s) = readEndpoint v.mem (output u)
  publicTrace := ∀ s u t v trace other, Entry profile s → Entry profile u → SamePublic profile s u →
    Completed profile s.pc (continuation s) s trace t → Completed profile u.pc (continuation u) u other v → trace = other
  disclosure := ∀ s u t v trace other, Entry profile s → Entry profile u → SamePublic profile s u →
    Completed profile s.pc (continuation s) s trace t → Completed profile u.pc (continuation u) u other v →
      trace = other ∧ t.readReg64 .x0 = v.readReg64 .x0 ∧ Frame s t ∧ Frame u v
  timing := ∀ (cost : Observation → Nat) s u t v trace other, Entry profile s → Entry profile u →
    SamePublic profile s u → Completed profile s.pc (continuation s) s trace t →
    Completed profile u.pc (continuation u) u other v → (trace.map cost).sum = (other.map cost).sum
  effects := ∀ s t trace, Entry profile s → Completed profile s.pc (continuation s) s trace t → EnvironmentalFrame s t

end Discv5.ShellEndpoint.ARM64
