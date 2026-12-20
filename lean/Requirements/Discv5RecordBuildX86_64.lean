import Requirements.Discv5IDSignX86_64
import Proofs.Baseline
import ImportedProofs.Secp256k1Sign.RecordReportX86_64

namespace Discv5.RecordBuild.X86_64
open X86
open Crypto.Baseline (Authority BorrowScope)
open Discv5.Baseline (Address Region)
open Crypto.X86_64 (byteView read64_write64)
open Crypto.ChaCha20.X86_64 (execute)
open Crypto.HMACSHA256 (stackRegion stackRegion_valid)
set_option maxRecDepth 46000
set_option maxHeartbeats 4200000
open Crypto.HMACSHA256 (regionSlice_inside)
open Crypto.HMACSHA256.X86_64 (ScopedAuthority)
open Crypto.X86_64 (Environment Event)
open Discv5.IDSign.X86_64 (Nested Preserved Scheduled)
open Discv5.IDVerify.X86_64.CallerABI (returnPC)
open Discv5.Copy.X86_64 (Observation)
open Discv5.Hash.X86_64 (allEvents)
open Discv5.IDSign.X86_64 (TextBounds)
open Crypto.P256.PointLoad.X86_64 (parentTrace)
attribute [local irreducible] reference signature wire

open Crypto.Baseline (AccessEvent EnvironmentAccess DataRace)

def linkedDigest (l : LinkLayout) (base : Address) : HashLink :=
  let hash := hashPC l base
  ⟨hash + BitVec.ofInt 64 (IDSign.X86_64.shaDistance l),
    hash + BitVec.ofInt 64 (IDSign.X86_64.keccakDistance l),
    IDSign.X86_64.shaRelocation l, IDSign.X86_64.keccakRelocation l⟩

/-- The loader fixes one slide for the wrapper and all nested call sites. The
caller keeps the continuation outside the callee's borrowed regions. -/
structure Invocation (l : LinkLayout) (base : Address) (x : Input) where
  cpu : Cpu
  pc : cpu.rip = base
  key : Vector UInt8 32
  scope : BorrowScope
  authority : Authority
  text : (⟨base,extent⟩ : Discv5.Baseline.Region).Valid
  loaded : ∀ i : Fin (bytes l).length,
    (byteView cpu.mem).read8 (base + BitVec.ofNat 64 i.val) = (bytes l)[i.val].toBitVec
  executeText : ∀ j < extent, canonical (base + BitVec.ofNat 64 j) = true ∧ authority.executable (base + BitVec.ofNat 64 j)
  readOnly : ∀ i < extent, ¬scope.exclusive (base + BitVec.ofNat 64 i)
  disjoint : ∀ q, scope.shared q → ¬scope.exclusive q
  continuation : ¬scope.protected (returnPC cpu)
  loans : Loans l (linkedDigest l base) scope authority cpu x key

variable {l : LinkLayout} {base : Address} {x : Input}

abbrev Invocation.Environment (c : Invocation l base x) :=
  Crypto.X86_64.Environment c.scope

def Invocation.Scheduled (c : Invocation l base x) (e : c.Environment) (tick : Nat)
    (v : Cpu) (tr : Report) (events : List AccessEvent) :=
  (∃ ts fields more obs, Observed l (linkedDigest l base) c.authority c.cpu x c.key e tick v ts fields more obs ∧
    tr = report ts fields more obs v ∧ events = accesses ts fields more obs v) ∧
  (execute leave v).rip = returnPC c.cpu ∧
  ∀ event ∈ events, ¬event.reads (returnPC c.cpu)

def Invocation.Published (c : Invocation l base x) (v : Cpu) :=
  PublicationResult (byteView c.cpu.mem) (byteView (execute leave v).mem) (statePtr c.cpu)
    (execute leave v).regs.rax x c.key

def layoutRequirements (l : LinkLayout) : Discv5.Baseline.Requirements where
  image := bytes l
  reference := ∀ base x (c : Invocation l base x) (e : c.Environment) tick,
    ∃ v tr events, c.Scheduled e tick v tr events ∧ c.Published v
  abi := ∀ base x (c : Invocation l base x) (e : c.Environment) tick,
    ∃ v tr events, c.Scheduled e tick v tr events ∧
      IDVerify.X86_64.CallerABI.Returned c.cpu v (execute leave v) ∧
      Crypto.X86_64.SHA.stablePlatform (execute leave v) = Crypto.X86_64.SHA.stablePlatform c.cpu
  memorySafety := ∀ base x (c : Invocation l base x) (e : c.Environment) tick,
    ∃ v tr events, c.Scheduled e tick v tr events ∧ Allowed c.scope events ∧
      ∀ q, c.scope.protected q → ¬footprint (statePtr c.cpu) (workPtr c.cpu) q →
        (byteView (execute leave v).mem).cells q = (byteView c.cpu.mem).cells q
  termination := ∀ base x (c : Invocation l base x) (e : c.Environment) tick,
    ∃ v tr events, c.Scheduled e tick v tr events ∧ tr.steps ≤ budget l c.cpu x
  concurrency := ∀ base x (c : Invocation l base x) (e : c.Environment) tick,
    ∃ v tr events, c.Scheduled e tick v tr events ∧
      ∀ event ∈ events, ∀ peer, EnvironmentAccess c.scope peer → ¬DataRace event peer
  publicTrace := ∀ base x (a b : Invocation l base x) (ea : a.Environment) (eb : b.Environment) ta tb,
    Public a.cpu b.cpu x a.key b.key →
    ∃ v w tr left right, a.Scheduled ea ta v tr left ∧ b.Scheduled eb tb w tr right
  disclosure := ∀ base x (c : Invocation l base x) (e : c.Environment) tick,
    ∃ v tr events, c.Scheduled e tick v tr events ∧ c.Published v ∧
      ((execute leave v).regs.rax ≠ 0 → ∀ j < 2096,
        stateAt (byteView (execute leave v).mem) (statePtr c.cpu) j = stateAt (byteView c.cpu.mem) (statePtr c.cpu) j)
  timing := ∀ base x (a b : Invocation l base x) (ea : a.Environment) (eb : b.Environment) ta tb
    (cost : Report → Nat), Public a.cpu b.cpu x a.key b.key →
    ∃ v w tr tr' left right, a.Scheduled ea ta v tr left ∧ b.Scheduled eb tb w tr' right ∧ cost tr = cost tr'
  effects := ∀ base x (c : Invocation l base x) (e : c.Environment) tick,
    ∃ v tr events, c.Scheduled e tick v tr events ∧
      ∀ event ∈ events, (∀ q, ¬event.releases q) ∧ (∀ q, ¬event.changesProtection q)

def requirements : Discv5.Baseline.Requirements where
  image := archiveBytes false
  reference := ∀ linked, (layoutRequirements linked).reference
  abi := ∀ linked, (layoutRequirements linked).abi
  memorySafety := ∀ linked, (layoutRequirements linked).memorySafety
  termination := ∀ linked, (layoutRequirements linked).termination
  concurrency := ∀ linked, (layoutRequirements linked).concurrency
  publicTrace := ∀ linked, (layoutRequirements linked).publicTrace
  disclosure := ∀ linked, (layoutRequirements linked).disclosure
  timing := ∀ linked, (layoutRequirements linked).timing
  effects := ∀ linked, (layoutRequirements linked).effects

end Discv5.RecordBuild.X86_64

namespace X86_64.discv5_record_build

abbrev requirements := Discv5.RecordBuild.X86_64.requirements

end X86_64.discv5_record_build
