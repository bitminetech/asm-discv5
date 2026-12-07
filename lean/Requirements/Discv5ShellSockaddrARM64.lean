import Models.Discv5ShellSockaddrARM64
import Reference.Discv5ShellSockaddr

namespace Discv5.ShellSockaddr.ARM64

open Arm64 Discv5.Baseline

def ProfileABI : Profile → SockaddrABI
  | .linux => .linux
  | .windows => .windows
  | .macos => .macos

def input (s : State) : Address := s.readReg64 .x0
def family (s : State) : Address := s.readReg64 .x1
def output (s : State) : Address := s.readReg64 .x2
def continuation (s : State) : Address := s.readReg64 .lr
def tag (s : State) : Address := s.mem.read64 (input s + 8#64)

def Within (base : Address) (size : Nat) (a : Address) : Prop :=
  ∃ i < size, a = base + BitVec.ofNat 64 i

def Span (base : Address) (size : Nat) (first : Address) (count : Nat) : Prop :=
  ∀ i < count, Within base size (first + BitVec.ofNat 64 i)

def SameCells (a b : Memory) (base : Address) (width : Nat) : Prop :=
  ∀ i < width, a.cells (base + BitVec.ofNat 64 i) = b.cells (base + BitVec.ofNat 64 i)

/-- A local loan of the typed, decoded endpoint and exclusive 32-byte
destination. The caller retains the input and prevents competing access to
the destination until return. Neither buffer is retained by this adapter.
The loader and caller provide executable code and the caller continuation.
The modeled ordinary-RAM reads exclude asynchronously reclaimable pages. -/
structure Entry (profile : Profile) (s : State) : Prop where
  image : ImageLoaded profile s.pc s.mem
  running : s.status = .Running
  codeValid : Region.Valid ⟨s.pc, 4 * profile.words.length⟩
  inputValid : Region.Valid ⟨input s, 32⟩
  outputValid : Region.Valid ⟨output s, 32⟩
  inputRead : s.mem.canRead (input s) 32 = true
  outputWrite : s.mem.canWrite (output s) 32 = true
  inputApart : ∀ a, Within (input s) 32 a → ¬ Within (output s) 32 a
  codeApart : ∀ a, Within s.pc (4 * profile.words.length) a → ¬ Within (output s) 32 a
  returnOutside : ¬ Within s.pc (4 * profile.words.length) (continuation s)
  returnAligned : (continuation s).toNat % 4 = 0
  returnExecutable : s.mem.canExec (continuation s) 4 = true
  stackAligned : s.sp.toNat % 16 = 0
  typedTag : tag s = 4#64 ∨ tag s = 6#64

def Encoded (s : State) : UDPEndpoint → Prop
  | .ipv4 e p =>
      e.udp = some p ∧ tag s = 4#64 ∧ s.mem.read64 (input s) = p.toBitVec.zeroExtend 64 ∧
      (∀ i : Fin 4, s.mem.read8 (input s + BitVec.ofNat 64 (16+i.val)) = e.ip[i].toBitVec) ∧
      (∀ i < 12, s.mem.read8 (input s + BitVec.ofNat 64 (20+i)) = 0)
  | .ipv6 e p =>
      e.udp = some p ∧ tag s = 6#64 ∧ s.mem.read64 (input s) = p.toBitVec.zeroExtend 64 ∧
      ∀ i : Fin 16, s.mem.read8 (input s + BitVec.ofNat 64 (16+i.val)) = e.ip[i].toBitVec

def Result (profile : Profile) (s t : State) (e : UDPEndpoint) : Prop :=
  let payload := sockaddr (ProfileABI profile) (UInt64.ofNat (family s).toNat) e
  t.readReg64 .x0 = BitVec.ofNat 64 payload.length ∧
    ∀ i < 32, t.mem.read8 (output s + BitVec.ofNat 64 i) = (payload.byte i).toBitVec

def SamePublic (s u : State) : Prop :=
  s.pc = u.pc ∧ input s = input u ∧ output s = output u ∧ family s = family u ∧
    tag s = tag u ∧ continuation s = continuation u

def Leased (profile : Profile) (s u : State) : Prop :=
  SameCells s.mem u.mem s.pc (4 * profile.words.length) ∧
  SameCells s.mem u.mem (input s) 32 ∧ SameCells s.mem u.mem (output s) 32

def EventGranted (profile : Profile) (s : State) (event : Observation) : Prop :=
  Span s.pc (4 * profile.words.length) event.pc 4 ∧ s.mem.canExec event.pc 4 = true ∧
  (∀ a w, event.read = some (a,w) → Span (input s) 32 a w ∧ s.mem.canRead a w = true) ∧
  ∀ a w, event.write = some (a,w) → Span (output s) 32 a w ∧ s.mem.canWrite a w = true

def MemoryFrame (s t : State) : Prop :=
  (∀ a, ¬ Within (output s) 32 a → t.mem.cells a = s.mem.cells a) ∧
  ∀ a, t.mem.perm a = s.mem.perm a

def Preserved (s t : State) : Prop :=
  t.status = .Running ∧ t.pc = continuation s ∧ t.sp = s.sp ∧
  ∀ r : BitVec 5, r ≠ 0 → r ≠ 9 → r ≠ 10 → r ≠ 11 → r ≠ 12 →
    t.regs.read r = s.regs.read r

def EnvironmentalFrame (s t : State) : Prop :=
  {t with pc := 0, regs := RegFile.empty, pstate := PState.zero, mem := Memory.empty} =
  {s with pc := 0, regs := RegFile.empty, pstate := PState.zero, mem := Memory.empty}

/-- The modeled hardware cost is a function of the retired addresses and
widths under the same public scheduling and cache context. This is an
ordinary-RAM scalar timing profile. Socket address and port octets are
released through the named destination. -/
def requirements (profile : Profile) : Baseline.Requirements where
  image := profile.image
  reference := ∀ s t trace e, Entry profile s → Encoded s e →
    Completed profile s.pc (continuation s) s trace t → Result profile s t e
  abi := ∀ s t trace, Entry profile s → Completed profile s.pc (continuation s) s trace t → Preserved s t
  memorySafety := ∀ s t trace, Entry profile s → Completed profile s.pc (continuation s) s trace t →
    (∀ event ∈ trace, EventGranted profile s event) ∧ MemoryFrame s t
  termination := ∀ s, Entry profile s → ∃ t trace,
    Completed profile s.pc (continuation s) s trace t ∧ trace.length ≤ 24 ∧
    ∀ u other, Completed profile s.pc (continuation s) s other u → u = t ∧ other = trace
  concurrency := ∀ s u t trace e, Entry profile s → Entry profile u → SamePublic s u → Leased profile s u →
    Encoded u e → Completed profile s.pc (continuation s) s trace t →
    ∃ v, Completed profile u.pc (continuation u) u trace v ∧ Result profile u v e
  publicTrace := ∀ s u t v trace other, Entry profile s → Entry profile u → SamePublic s u →
    Completed profile s.pc (continuation s) s trace t →
    Completed profile u.pc (continuation u) u other v → trace = other
  disclosure := ∀ s u t v trace other, Entry profile s → Entry profile u → SamePublic s u →
    Completed profile s.pc (continuation s) s trace t →
    Completed profile u.pc (continuation u) u other v →
    trace = other ∧ t.readReg64 .x0 = v.readReg64 .x0 ∧ MemoryFrame s t ∧ MemoryFrame u v
  timing := ∀ (cost : Observation → Nat) s u t v trace other, Entry profile s → Entry profile u →
    SamePublic s u → Completed profile s.pc (continuation s) s trace t →
    Completed profile u.pc (continuation u) u other v → (trace.map cost).sum = (other.map cost).sum
  effects := ∀ s t trace, Entry profile s → Completed profile s.pc (continuation s) s trace t →
    EnvironmentalFrame s t

abbrev linuxRequirements := requirements .linux
abbrev windowsRequirements := requirements .windows
abbrev macosRequirements := requirements .macos

end Discv5.ShellSockaddr.ARM64
