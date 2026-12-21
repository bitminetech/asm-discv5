import Requirements.Discv5RecordBuildARM64
import Models.Discv5Init
import ImportedProofs.Secp256k1Sign.InitPublish

namespace Discv5.Init.ARM64.Build
open Discv5.RecordBuild
open Discv5.RecordBuild.ARM64
open Arm64 Crypto.ARM64.Imported
open Discv5.Baseline (Address)
open Discv5.Hash.ARM64 (CallWords CallTrace)
open Discv5.Copy.ARM64 (Observation)
open Crypto.Baseline (BorrowScope Authority)
open Crypto.HMACSHA256.ARM64 (ScopedPermissions decodedEvents)
open Discv5.IDSign.ARM64 (Nested Scheduled)
set_option maxRecDepth 44000
set_option maxHeartbeats 4200000
attribute [local irreducible] RecordBuild.reference signature wire

open Crypto.Baseline (AccessEvent EnvironmentAccess DataRace)

/-- The executable caller remains shared throughout an inlined RecordBuild run.
    The standalone first-return argument uses a return address outside the
    borrow, which cannot describe executable text in the calling wrapper. -/
def CallerText (scope : BorrowScope) (cpu : State) :=
  ∀ j < Discv5.Init.ARM64.extent,
    let q := (cpu.readReg64 .lr) - BitVec.ofNat 64 (Discv5.Init.ARM64.site .build + 4) + BitVec.ofNat 64 j
    scope.shared q ∧ ¬footprint (statePtr cpu) (workPtr cpu) q

structure Call (l : LinkLayout) (base : Address) (x : Input) where
  cpu : State
  pc : cpu.pc = base
  key : Vector UInt8 32
  scope : BorrowScope
  authority : Authority
  fpcr : BitVec 32
  aligned : base.toNat % 4 = 0
  back : (cpu.readReg64 .lr).toNat % 4 = 0
  text : (⟨base,Discv5.RecordBuild.ARM64.extent⟩ : Discv5.Baseline.Region).Valid
  loaded : ∀ i : Fin (Discv5.RecordBuild.ARM64.bytes l).length,
    cpu.mem.read8 (base + BitVec.ofNat 64 i.val) = (Discv5.RecordBuild.ARM64.bytes l)[i.val].toBitVec
  executeText : cpu.mem.canExec base Discv5.RecordBuild.ARM64.extent = true
  readOnly : ∀ i < Discv5.RecordBuild.ARM64.extent, ¬scope.exclusive (base + BitVec.ofNat 64 i)
  disjoint : ∀ q, scope.shared q → ¬scope.exclusive q
  continuation : CallerText scope cpu
  loans : Loans l (linkedDigest l base) scope authority cpu x key

variable {l : LinkLayout} {base : Address} {x : Input}

abbrev Call.Environment (c : Call l base x) :=
  BorrowEnvironment c.scope (fun _ => True)

def Call.Scheduled (c : Call l base x) (e : c.Environment) (tick : Nat)
    (v : State) (tr : Report) (events : List AccessEvent) :=
  (∃ ts fields more obs, Observed l (linkedDigest l base) c.authority c.fpcr c.cpu x c.key e tick v ts fields more obs ∧
    tr = report ts fields more obs v ∧ events = accesses ts fields more obs v) ∧
  (runDecoded leave v).pc = c.cpu.readReg64 .lr ∧
  ∀ j < Discv5.Init.ARM64.extent,
    let q := (c.cpu.readReg64 .lr) - BitVec.ofNat 64 (Discv5.Init.ARM64.site .build + 4) + BitVec.ofNat 64 j
    (runDecoded leave v).mem.cells q = c.cpu.mem.cells q

theorem Call.protect {c : Call l base x}
    {v : State}
    (frame : ∀ q, c.scope.protected q → ¬footprint (statePtr c.cpu) (workPtr c.cpu) q →
      (runDecoded leave v).mem.cells q = c.cpu.mem.cells q) :
    ∀ j < Discv5.Init.ARM64.extent,
      let q := (c.cpu.readReg64 .lr) - BitVec.ofNat 64 (Discv5.Init.ARM64.site .build + 4) + BitVec.ofNat 64 j
      (runDecoded leave v).mem.cells q = c.cpu.mem.cells q :=
  fun j hj => frame _ (.inl (c.continuation j hj).1) (c.continuation j hj).2


def Published (a : Call l base x) (v : State) :=
  PublicationResult a.cpu.mem (runDecoded leave v).mem (statePtr a.cpu) ((runDecoded leave v).readReg64 .x0) x a.key

theorem pair (a b : Call l base x) (ea : a.Environment) (eb : b.Environment) (ta tb : Nat)
    (same : Discv5.RecordBuild.ARM64.Public a.cpu b.cpu x a.key b.key) :
    ∃ v w tr xs ys, a.Scheduled ea ta v tr xs ∧ b.Scheduled eb tb w tr ys ∧
      Allowed a.scope xs ∧ Allowed b.scope ys ∧ Published a v ∧ Published b w := by
  obtain ⟨v,w,ts,fields,more,more',obs,left,right,calls,exit⟩ :=
    a.loans.resources.observed b.loans.resources a.fpcr b.fpcr ea eb ta tb same
  have ga := left.guarantees a.loans.resources
  have gb := right.guarantees b.loans.resources
  refine ⟨v,w,_,_,_,⟨⟨ts,fields,more,obs,left,rfl,rfl⟩,
    ga.2.1.1.pc,Call.protect (c := a) (v := v) ga.2.2.1⟩,
    ⟨⟨ts,fields,more',obs,right,report_public calls exit ts fields obs,rfl⟩,
      gb.2.1.1.pc,Call.protect (c := b) (v := w) gb.2.2.1⟩,left.safe a.loans,right.safe b.loans,?_,?_⟩
  · exact (left.guarantees a.loans.resources).1
  · exact (right.guarantees b.loans.resources).1

theorem Published.result {a : Call l base x} {v : State}
    {c : Config} {d : EthLibIdentity.Cryptography.Secp256k1.Fn}
    (h : Published a v) (ok : c.scalar = some d) (input : x = c.record d) (secret : a.key = c.key)
    (bytes : Change.Same (stateAt a.cpu.mem (statePtr a.cpu)) (Init.stage c d)) :
    Built c ((runDecoded leave v).readReg64 .x0) (stateAt (runDecoded leave v).mem (statePtr a.cpu)) := by
  apply Init.built ok bytes
  rw [← input,← secret]
  exact h

end Discv5.Init.ARM64.Build
