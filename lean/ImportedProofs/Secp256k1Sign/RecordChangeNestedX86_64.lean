import Requirements.Discv5RecordBuildX86_64
import Models.Discv5RecordChange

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

/-- The executable caller remains shared throughout an inlined RecordBuild run.
    The standalone first-return argument uses a return address outside the
    borrow, which cannot describe executable text in the calling wrapper. -/
def CallerText (scope : BorrowScope) (cpu : Cpu) :=
  ∀ j < Discv5.RecordChange.X86_64.bytes.length,
    let q := (returnPC cpu) - 113 + BitVec.ofNat 64 j
    scope.shared q ∧ ¬footprint (statePtr cpu) (workPtr cpu) q

structure NestedBuild (l : LinkLayout) (base : Address) (x : Input) where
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
  continuation : CallerText scope cpu
  loans : Loans l (linkedDigest l base) scope authority cpu x key

variable {l : LinkLayout} {base : Address} {x : Input}

abbrev NestedBuild.Environment (c : NestedBuild l base x) :=
  Crypto.X86_64.Environment c.scope

def NestedBuild.Scheduled (c : NestedBuild l base x) (e : c.Environment) (tick : Nat)
    (v : Cpu) (tr : Report) (events : List AccessEvent) :=
  (∃ ts fields more obs, Observed l (linkedDigest l base) c.authority c.cpu x c.key e tick v ts fields more obs ∧
    tr = report ts fields more obs v ∧ events = accesses ts fields more obs v) ∧
  (execute leave v).rip = returnPC c.cpu ∧
  ∀ j < Discv5.RecordChange.X86_64.bytes.length,
    let q := (returnPC c.cpu) - 113 + BitVec.ofNat 64 j
    (byteView (execute leave v).mem).cells q = (byteView c.cpu.mem).cells q

theorem NestedBuild.protect {c : NestedBuild l base x}
    {v : Cpu}
    (frame : ∀ q, c.scope.protected q → ¬footprint (statePtr c.cpu) (workPtr c.cpu) q →
      (byteView (execute leave v).mem).cells q = (byteView c.cpu.mem).cells q) :
    ∀ j < Discv5.RecordChange.X86_64.bytes.length,
      let q := (returnPC c.cpu) - 113 + BitVec.ofNat 64 j
      (byteView (execute leave v).mem).cells q = (byteView c.cpu.mem).cells q :=
  fun j hj => frame _ (.inl (c.continuation j hj).1) (c.continuation j hj).2

end Discv5.RecordBuild.X86_64
