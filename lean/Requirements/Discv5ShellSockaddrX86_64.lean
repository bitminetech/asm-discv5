import Models.Discv5ShellSockaddrX86_64
import Reference.Discv5ShellSockaddr

namespace Discv5.ShellSockaddr.X86_64

open X86 Discv5.Baseline
open Discv5.Action.X86_64 (Access)
open Discv5.Zero.X86_64 (Grants)

def profileABI : Profile → SockaddrABI
  | .linux => .linux
  | .windows => .windows
  | .macos => .macos

def input (s : Cpu) : Address := s.regs.rdi
def output (s : Cpu) : Address := s.regs.rdx
def family (s : Cpu) : Address := s.regs.rsi
def tag (s : Cpu) : Address := s.mem.readSize .q (input s + 8#64)
def continuation (s : Cpu) : Address := s.mem.readSize .q s.regs.rsp

def code (profile : Profile) (s : Cpu) : Region := ⟨s.rip, profile.image.length⟩
def inputRegion (s : Cpu) : Region := ⟨input s, 32⟩
def outputRegion (s : Cpu) : Region := ⟨output s, 32⟩
def returnSlot (s : Cpu) : Region := ⟨s.regs.rsp, 8⟩

def Span (region : Region) (start : Address) (width : Nat) : Prop :=
  ∀ k < width, region.Contains (start + BitVec.ofNat 64 k)

/-- Ordinary RAM loans from the caller subtype. Code and the typed endpoint
remain stable, the writable 32 bytes are exclusive through the first return,
and the caller retains the canonical executable return address and stack word.
The native wrapper uses this same internal register ABI on the three targets. -/
structure Entry (profile : Profile) (grants : Grants) (s : Cpu) : Prop where
  image : ImageLoaded profile s.rip s.mem
  running : s.ms = none
  codeValid : (code profile s).Valid
  inputValid : (inputRegion s).Valid
  outputValid : (outputRegion s).Valid
  stackValid : (returnSlot s).Valid
  stackAligned : s.regs.rsp.toNat % 16 = 8
  resumedSPCanonical : canonical (s.regs.rsp + 8#64) = true
  codeGrant : ∀ a, (code profile s).Contains a → grants.executable a ∧ canonical a = true
  readGrant : ∀ a, (inputRegion s).Contains a ∨ (returnSlot s).Contains a →
    grants.readable a ∧ canonical a = true
  writeGrant : ∀ a, (outputRegion s).Contains a → grants.writable a ∧ canonical a = true
  codeApart : (code profile s).Disjoint (outputRegion s)
  inputApart : (inputRegion s).Disjoint (outputRegion s)
  stackApart : (returnSlot s).Disjoint (outputRegion s)
  returnOutside : ¬ (code profile s).Contains (continuation s)
  returnCanonical : canonical (continuation s) = true
  returnExec : grants.executable (continuation s)
  typedTag : tag s = 4#64 ∨ tag s = 6#64

def Encoded (s : Cpu) : UDPEndpoint → Prop
  | .ipv4 e p =>
    e.udp = some p ∧ tag s = 4#64 ∧ s.mem.readSize .q (input s) = p.toBitVec.zeroExtend 64 ∧
    (∀ i : Fin 4, s.mem.read (input s + BitVec.ofNat 64 (16+i.val)) = e.ip[i].toBitVec) ∧
    (∀ i < 12, s.mem.read (input s + BitVec.ofNat 64 (20+i)) = 0)
  | .ipv6 e p =>
    e.udp = some p ∧ tag s = 6#64 ∧ s.mem.readSize .q (input s) = p.toBitVec.zeroExtend 64 ∧
    ∀ i : Fin 16, s.mem.read (input s + BitVec.ofNat 64 (16+i.val)) = e.ip[i].toBitVec

def Result (profile : Profile) (s t : Cpu) (e : UDPEndpoint) : Prop :=
  let payload := sockaddr (profileABI profile) (UInt64.ofNat (family s).toNat) e
  t.regs.rax = BitVec.ofNat 64 payload.length ∧
  ∀ i < 32, t.mem.read (output s + BitVec.ofNat 64 i) = (payload.byte i).toBitVec

def EventGranted (profile : Profile) (grants : Grants) (s : Cpu) (event : Access) : Prop :=
  (∀ k < event.width, let a := event.pc + BitVec.ofNat 64 k
    (code profile s).Contains a ∧ grants.executable a ∧ canonical a = true) ∧
  (∀ a w, event.read = some (a,w) → ∀ k < w, let p := a + BitVec.ofNat 64 k
    ((inputRegion s).Contains p ∨ (returnSlot s).Contains p) ∧ grants.readable p ∧ canonical p = true) ∧
  ∀ a w, event.write = some (a,w) → ∀ k < w, let p := a + BitVec.ofNat 64 k
    (outputRegion s).Contains p ∧ grants.writable p ∧ canonical p = true

def Frame (s : Cpu) (m : Mem) : Prop :=
  ∀ a, ¬ (outputRegion s).Contains a → m.read a = s.mem.read a

def SamePublic (s t : Cpu) : Prop :=
  s.rip = t.rip ∧ input s = input t ∧ output s = output t ∧ family s = family t ∧
    tag s = tag t ∧ s.regs.rsp = t.regs.rsp ∧ continuation s = continuation t

def Leased (profile : Profile) (s u : Cpu) : Prop :=
  ∀ r ∈ [code profile s, inputRegion s, outputRegion s, returnSlot s], ∀ a,
    r.Contains a → s.mem.read a = u.mem.read a

def Preserved (s t : Cpu) : Prop :=
  t.ms = none ∧ t.rip = continuation s ∧ t.regs.rsp = s.regs.rsp + 8#64 ∧
  ∀ r : GPR, r ∉ [.rax, .rcx, .r8, .r9, .rsp] → t.regs.get r = s.regs.get r

def Effects (s t : Cpu) : Prop :=
  t.flags.df = s.flags.df ∧ t.oracle.bits = s.oracle.bits ∧ t.fsBase = s.fsBase ∧ t.gsBase = s.gsBase ∧
  t.xmm = s.xmm ∧ t.mxcsr = s.mxcsr ∧ t.mmx = s.mmx

/-- Trace costs assume ordinary RAM under the same public scheduling and
cache context, with scalar operations of a given observation having
data-independent cost. Output address and UDP port are released through
the explicit destination; endpoint and socket family tags are public. -/
def requirements (profile : Profile) : Baseline.Requirements where
  image := profile.image
  reference := ∀ g s t trace e, Entry profile g s → Encoded s e →
    Completed profile s.rip (continuation s) s trace t → Result profile s t e
  abi := ∀ g s t trace, Entry profile g s → Completed profile s.rip (continuation s) s trace t → Preserved s t
  memorySafety := ∀ g s t trace, Entry profile g s → Completed profile s.rip (continuation s) s trace t →
    (∀ e ∈ trace, EventGranted profile g s e) ∧ Frame s t.mem
  termination := ∀ g s, Entry profile g s → ∃ t trace,
    Completed profile s.rip (continuation s) s trace t ∧ trace.length ≤ 26 ∧
    ∀ u other, Completed profile s.rip (continuation s) s other u → u = t ∧ other = trace
  concurrency := ∀ g s u t trace e, Entry profile g s → Entry profile g u → SamePublic s u → Leased profile s u →
    Encoded u e → Completed profile s.rip (continuation s) s trace t →
    ∃ v, Completed profile u.rip (continuation u) u trace v ∧ Result profile u v e
  publicTrace := ∀ g s u t v trace other, Entry profile g s → Entry profile g u → SamePublic s u →
    Completed profile s.rip (continuation s) s trace t →
    Completed profile u.rip (continuation u) u other v → trace = other
  disclosure := ∀ g s u t v trace other, Entry profile g s → Entry profile g u → SamePublic s u →
    Completed profile s.rip (continuation s) s trace t →
    Completed profile u.rip (continuation u) u other v →
    trace = other ∧ t.regs.rax = v.regs.rax ∧ Frame s t.mem ∧ Frame u v.mem
  timing := ∀ (cost : Access → Nat) g s u t v trace other, Entry profile g s → Entry profile g u →
    SamePublic s u → Completed profile s.rip (continuation s) s trace t →
    Completed profile u.rip (continuation u) u other v → (trace.map cost).sum = (other.map cost).sum
  effects := ∀ g s t trace, Entry profile g s → Completed profile s.rip (continuation s) s trace t → Effects s t

end Discv5.ShellSockaddr.X86_64
