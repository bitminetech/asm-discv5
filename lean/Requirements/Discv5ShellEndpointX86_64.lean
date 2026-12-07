import Models.Discv5ShellEndpointX86_64
import Reference.Discv5ShellEndpoint

namespace Discv5.ShellEndpoint.X86_64

open X86 Discv5.Baseline
open Discv5.Action.X86_64 (Access)
open Discv5.Zero.X86_64 (Grants)

def input (s : Cpu) : Address := s.regs.rdi
def output (s : Cpu) : Address := s.regs.rsi
def continuation (s : Cpu) : Address := s.mem.readSize .q s.regs.rsp

def code (profile : Profile) (s : Cpu) : Region := ⟨s.rip, (image profile).length⟩
def inputRegion (s : Cpu) : Region := ⟨input s, 24⟩
def outputRegion (s : Cpu) : Region := ⟨output s, 32⟩
def returnSlot (s : Cpu) : Region := ⟨s.regs.rsp, 8⟩

def family (profile : Profile) (s : Cpu) : Address :=
  if profile = .macos then s.mem.readSize .b (input s + 1#64)
  else s.mem.readSize .w (input s)

def familyTag (profile : Profile) (s : Cpu) : BitVec 16 :=
  if family profile s = 2 then 2
  else if family profile s = inet6 profile then 10 else 0

def lowPrefix (s : Cpu) : Bool :=
  (s.mem.readSize .q (input s + 8#64) ||| s.mem.readSize .w (input s + 16#64)) == 0#64

def mappedTag (s : Cpu) : Bool := s.mem.readSize .w (input s + 18#64) == 65535#64

def fields (profile : Profile) (s : Cpu) : Sockaddr :=
  ⟨familyTag profile s, UInt8.ofBitVec (s.mem.read (input s + 2#64)),
    UInt8.ofBitVec (s.mem.read (input s + 3#64)), (s.mem.readSize .d (input s + 4#64)).truncate 32,
    s.mem.readSize .q (input s + 8#64), s.mem.readSize .q (input s + 16#64)⟩

def readEndpoint (m : Mem) (p : Address) : Discv5.ENREndpoint.Endpoint :=
  ⟨m.readSize .q p, m.readSize .q (p+8#64), m.readSize .q (p+16#64), m.readSize .q (p+24#64)⟩

def Span (region : Region) (start : Address) (width : Nat) : Prop :=
  ∀ k < width, region.Contains (start + BitVec.ofNat 64 k)

/-- Ordinary RAM loans from the caller subtype. Code and the native socket address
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

def Result (profile : Profile) (s t : Cpu) : Prop :=
  let expected := Discv5.ShellEndpoint.reference (fields profile s)
  t.regs.rax = expected.1 ∧ readEndpoint t.mem (output s) = expected.2

def EventGranted (profile : Profile) (grants : Grants) (s : Cpu) (event : Access) : Prop :=
  (∀ k < event.width, let a := event.pc + BitVec.ofNat 64 k
    (code profile s).Contains a ∧ grants.executable a ∧ canonical a = true) ∧
  (∀ a w, event.read = some (a,w) → ∀ k < w, let p := a + BitVec.ofNat 64 k
    ((inputRegion s).Contains p ∨ (returnSlot s).Contains p) ∧ grants.readable p ∧ canonical p = true) ∧
  ∀ a w, event.write = some (a,w) → ∀ k < w, let p := a + BitVec.ofNat 64 k
    (outputRegion s).Contains p ∧ grants.writable p ∧ canonical p = true

def Frame (s : Cpu) (m : Mem) : Prop :=
  ∀ a, ¬ (outputRegion s).Contains a → m.read a = s.mem.read a

structure SamePublic (profile : Profile) (s t : Cpu) : Prop where
  pc : s.rip = t.rip
  source : input s = input t
  dest : output s = output t
  sp : s.regs.rsp = t.regs.rsp
  link : continuation s = continuation t
  tag : familyTag profile s = familyTag profile t
  prefixEq : familyTag profile s = 10#16 → lowPrefix s = lowPrefix t
  marker : familyTag profile s = 10#16 → lowPrefix s = true → mappedTag s = mappedTag t

def SameReadBytes (s u : Cpu) : Prop :=
  ∀ i < 24, s.mem.read (input s + BitVec.ofNat 64 i) =
    u.mem.read (input u + BitVec.ofNat 64 i)

def Leased (profile : Profile) (s u : Cpu) : Prop :=
  ∀ r ∈ [code profile s, inputRegion s, outputRegion s, returnSlot s], ∀ a,
    r.Contains a → s.mem.read a = u.mem.read a

def Preserved (s t : Cpu) : Prop :=
  t.ms = none ∧ t.rip = continuation s ∧ t.regs.rsp = s.regs.rsp + 8#64 ∧
  ∀ r : GPR, r ∉ [.rax, .rcx, .rdx, .rsp] → t.regs.get r = s.regs.get r

def Effects (s t : Cpu) : Prop :=
  t.flags.df = s.flags.df ∧ t.oracle.bits = s.oracle.bits ∧ t.fsBase = s.fsBase ∧ t.gsBase = s.gsBase ∧
  t.xmm = s.xmm ∧ t.mxcsr = s.mxcsr ∧ t.mmx = s.mmx

/-- Trace costs assume ordinary RAM under the same public scheduling and
cache context, with scalar operations of a given observation having
data-independent cost. Normalized family and the branch decisions of IPv4
mapping on IPv6 are public routing metadata. Only the 24 socket address
bytes that can be accessed are leased; IPv6 scope ID and macOS length bytes
are not observed (the macOS family fetch is one byte at offset one). -/
def requirements (profile : Profile) : Baseline.Requirements where
  image := image profile
  reference := ∀ g s t trace, Entry profile g s →
    Completed profile s.rip (continuation s) s trace t → Result profile s t
  abi := ∀ g s t trace, Entry profile g s → Completed profile s.rip (continuation s) s trace t → Preserved s t
  memorySafety := ∀ g s t trace, Entry profile g s → Completed profile s.rip (continuation s) s trace t →
    (∀ e ∈ trace, EventGranted profile g s e) ∧ Frame s t.mem
  termination := ∀ g s, Entry profile g s → ∃ t trace,
    Completed profile s.rip (continuation s) s trace t ∧ trace.length ≤ 28 ∧
    ∀ u other, Completed profile s.rip (continuation s) s other u → u = t ∧ other = trace
  concurrency := ∀ g s u t trace, Entry profile g s → Entry profile g u → SamePublic profile s u → Leased profile s u →
    Completed profile s.rip (continuation s) s trace t →
    ∃ v, Completed profile u.rip (continuation u) u trace v ∧ Result profile u v
  publicTrace := ∀ g s u t v trace other, Entry profile g s → Entry profile g u → SamePublic profile s u →
    Completed profile s.rip (continuation s) s trace t →
    Completed profile u.rip (continuation u) u other v → trace = other
  disclosure := ∀ g s u t v trace other, Entry profile g s → Entry profile g u → SamePublic profile s u →
    Completed profile s.rip (continuation s) s trace t →
    Completed profile u.rip (continuation u) u other v →
    trace = other ∧ t.regs.rax = v.regs.rax ∧ Frame s t.mem ∧ Frame u v.mem ∧
    (SameReadBytes s u → readEndpoint t.mem (output s) = readEndpoint v.mem (output u))
  timing := ∀ (cost : Access → Nat) g s u t v trace other, Entry profile g s → Entry profile g u →
    SamePublic profile s u → Completed profile s.rip (continuation s) s trace t →
    Completed profile u.rip (continuation u) u other v → (trace.map cost).sum = (other.map cost).sum
  effects := ∀ g s t trace, Entry profile g s → Completed profile s.rip (continuation s) s trace t → Effects s t

end Discv5.ShellEndpoint.X86_64
