import Requirements.Discv5RecordBuildARM64
import Models.Discv5RecordChange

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

/-- The executable caller remains shared throughout an inlined RecordBuild run.
    The standalone first-return argument uses a return address outside the
    borrow, which cannot describe executable text in the calling wrapper. -/
def CallerText (scope : BorrowScope) (cpu : State) :=
  ∀ j < Discv5.RecordChange.ARM64.bytes.length,
    let q := (cpu.readReg64 .lr) - 140 + BitVec.ofNat 64 j
    scope.shared q ∧ ¬footprint (statePtr cpu) (workPtr cpu) q

structure NestedBuild (l : LinkLayout) (base : Address) (x : Input) where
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
  continuation : CallerText scope cpu
  loans : Loans l (linkedDigest l base) scope authority cpu x key

variable {l : LinkLayout} {base : Address} {x : Input}

abbrev NestedBuild.Environment (c : NestedBuild l base x) :=
  BorrowEnvironment c.scope (fun _ => True)

def NestedBuild.Scheduled (c : NestedBuild l base x) (e : c.Environment) (tick : Nat)
    (v : State) (tr : Report) (events : List AccessEvent) :=
  (∃ ts fields more obs, Observed l (linkedDigest l base) c.authority c.fpcr c.cpu x c.key e tick v ts fields more obs ∧
    tr = report ts fields more obs v ∧ events = accesses ts fields more obs v) ∧
  (runDecoded leave v).pc = c.cpu.readReg64 .lr ∧
  ∀ j < Discv5.RecordChange.ARM64.bytes.length,
    let q := (c.cpu.readReg64 .lr) - 140 + BitVec.ofNat 64 j
    (runDecoded leave v).mem.cells q = c.cpu.mem.cells q

theorem NestedBuild.protect {c : NestedBuild l base x}
    {v : State}
    (frame : ∀ q, c.scope.protected q → ¬footprint (statePtr c.cpu) (workPtr c.cpu) q →
      (runDecoded leave v).mem.cells q = c.cpu.mem.cells q) :
    ∀ j < Discv5.RecordChange.ARM64.bytes.length,
      let q := (c.cpu.readReg64 .lr) - 140 + BitVec.ofNat 64 j
      (runDecoded leave v).mem.cells q = c.cpu.mem.cells q :=
  fun j hj => frame _ (.inl (c.continuation j hj).1) (c.continuation j hj).2

end Discv5.RecordBuild.ARM64
