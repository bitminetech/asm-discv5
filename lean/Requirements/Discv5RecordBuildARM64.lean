import Proofs.Baseline
import ImportedProofs.Secp256k1Sign.RecordReportARM64

namespace Discv5.RecordBuild.ARM64
open Arm64 Crypto.ARM64.Imported
open Discv5.Baseline (Address)
open Discv5.Hash.ARM64 (CallWords CallTrace)
open Discv5.Copy.ARM64 (Observation)
open Crypto.Baseline (BorrowScope Authority)
open Crypto.HMACSHA256.ARM64 (ScopedPermissions decodedEvents)
open Discv5.IDSign.ARM64 (Nested Scheduled)
set_option maxRecDepth 44000
set_option maxHeartbeats 4200000
attribute [local irreducible] reference signature wire

open Crypto.Baseline (AccessEvent EnvironmentAccess DataRace)

def linkedDigest (l : LinkLayout) (base : Address) : HashLink :=
  let sha := target l base .digest + IDSign.ARM64.hashShaOffset l
  ⟨target l base .contentCopy,sha,sha + 896,IDSign.ARM64.hashCalls l⟩

/-- The loader fixes one slide for the wrapper and all nested call sites. The
caller keeps the continuation outside the callee's borrowed regions. -/
structure Invocation (l : LinkLayout) (base : Address) (x : Input) where
  cpu : State
  pc : cpu.pc = base
  key : Vector UInt8 32
  scope : BorrowScope
  authority : Authority
  fpcr : BitVec 32
  aligned : base.toNat % 4 = 0
  back : (cpu.readReg64 .lr).toNat % 4 = 0
  text : (⟨base,extent⟩ : Discv5.Baseline.Region).Valid
  loaded : ∀ i : Fin (bytes l).length,
    cpu.mem.read8 (base + BitVec.ofNat 64 i.val) = (bytes l)[i.val].toBitVec
  executeText : cpu.mem.canExec base extent = true
  readOnly : ∀ i < extent, ¬scope.exclusive (base + BitVec.ofNat 64 i)
  disjoint : ∀ q, scope.shared q → ¬scope.exclusive q
  continuation : ¬scope.protected (cpu.readReg64 .lr)
  loans : Loans l (linkedDigest l base) scope authority cpu x key

variable {l : LinkLayout} {base : Address} {x : Input}

abbrev Invocation.Environment (c : Invocation l base x) :=
  BorrowEnvironment c.scope (fun _ => True)

def Invocation.Scheduled (c : Invocation l base x) (e : c.Environment) (tick : Nat)
    (v : State) (tr : Report) (events : List AccessEvent) :=
  (∃ ts fields more obs, Observed l (linkedDigest l base) c.authority c.fpcr c.cpu x c.key e tick v ts fields more obs ∧
    tr = report ts fields more obs v ∧ events = accesses ts fields more obs v) ∧
  (runDecoded leave v).pc = c.cpu.readReg64 .lr ∧
  ∀ event ∈ events, ¬event.reads (c.cpu.readReg64 .lr)

def Invocation.Published (c : Invocation l base x) (v : State) :=
  PublicationResult c.cpu.mem (runDecoded leave v).mem (statePtr c.cpu)
    ((runDecoded leave v).readReg64 .x0) x c.key

def layoutRequirements (l : LinkLayout) : Discv5.Baseline.Requirements where
  image := bytes l
  reference := ∀ base x (c : Invocation l base x) (e : c.Environment) tick,
    ∃ v tr events, c.Scheduled e tick v tr events ∧ c.Published v
  abi := ∀ base x (c : Invocation l base x) (e : c.Environment) tick,
    ∃ v tr events, c.Scheduled e tick v tr events ∧
      Returned c.cpu (runDecoded leave v) ∧ Crypto.HMACSHA256.ARM64.FinishPlatform c.cpu (runDecoded leave v)
  memorySafety := ∀ base x (c : Invocation l base x) (e : c.Environment) tick,
    ∃ v tr events, c.Scheduled e tick v tr events ∧ Allowed c.scope events ∧
      ∀ q, c.scope.protected q → ¬footprint (statePtr c.cpu) (workPtr c.cpu) q →
        (runDecoded leave v).mem.cells q = c.cpu.mem.cells q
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
      ((runDecoded leave v).readReg64 .x0 ≠ 0 → ∀ j < 2096,
        stateAt (runDecoded leave v).mem (statePtr c.cpu) j = stateAt c.cpu.mem (statePtr c.cpu) j)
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

end Discv5.RecordBuild.ARM64

namespace ARM64.discv5_record_build

abbrev requirements := Discv5.RecordBuild.ARM64.requirements

end ARM64.discv5_record_build
