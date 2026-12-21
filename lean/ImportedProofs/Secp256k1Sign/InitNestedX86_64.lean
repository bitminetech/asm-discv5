import Requirements.Discv5RecordBuildX86_64
import Models.Discv5Init
import ImportedProofs.Secp256k1Sign.InitPublish

namespace Discv5.Init.X86_64.Build
open Discv5.RecordBuild
open Discv5.RecordBuild.X86_64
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
attribute [local irreducible] RecordBuild.reference signature wire

open Crypto.Baseline (AccessEvent EnvironmentAccess DataRace)

/-- The executable caller remains shared throughout an inlined RecordBuild run.
    The standalone first-return argument uses a return address outside the
    borrow, which cannot describe executable text in the calling wrapper. -/
def CallerText (scope : BorrowScope) (cpu : Cpu) :=
  ∀ j < Discv5.Init.X86_64.extent,
    let q := (returnPC cpu) - BitVec.ofNat 64 (Discv5.Init.X86_64.site .build + 5) + BitVec.ofNat 64 j
    scope.shared q ∧ ¬footprint (statePtr cpu) (workPtr cpu) q

structure Call (l : LinkLayout) (base : Address) (x : Input) where
  cpu : Cpu
  pc : cpu.rip = base
  key : Vector UInt8 32
  scope : BorrowScope
  authority : Authority
  text : (⟨base,Discv5.RecordBuild.X86_64.extent⟩ : Discv5.Baseline.Region).Valid
  loaded : ∀ i : Fin (Discv5.RecordBuild.X86_64.bytes l).length,
    (byteView cpu.mem).read8 (base + BitVec.ofNat 64 i.val) = (Discv5.RecordBuild.X86_64.bytes l)[i.val].toBitVec
  executeText : ∀ j < Discv5.RecordBuild.X86_64.extent, canonical (base + BitVec.ofNat 64 j) = true ∧ authority.executable (base + BitVec.ofNat 64 j)
  readOnly : ∀ i < Discv5.RecordBuild.X86_64.extent, ¬scope.exclusive (base + BitVec.ofNat 64 i)
  disjoint : ∀ q, scope.shared q → ¬scope.exclusive q
  continuation : CallerText scope cpu
  loans : Loans l (linkedDigest l base) scope authority cpu x key

variable {l : LinkLayout} {base : Address} {x : Input}

abbrev Call.Environment (c : Call l base x) :=
  Crypto.X86_64.Environment c.scope

def Call.Scheduled (c : Call l base x) (e : c.Environment) (tick : Nat)
    (v : Cpu) (tr : Report) (events : List AccessEvent) :=
  (∃ ts fields more obs, Observed l (linkedDigest l base) c.authority c.cpu x c.key e tick v ts fields more obs ∧
    tr = report ts fields more obs v ∧ events = accesses ts fields more obs v) ∧
  (execute leave v).rip = returnPC c.cpu ∧
  ∀ j < Discv5.Init.X86_64.extent,
    let q := (returnPC c.cpu) - BitVec.ofNat 64 (Discv5.Init.X86_64.site .build + 5) + BitVec.ofNat 64 j
    (byteView (execute leave v).mem).cells q = (byteView c.cpu.mem).cells q

theorem Call.protect {c : Call l base x}
    {v : Cpu}
    (frame : ∀ q, c.scope.protected q → ¬footprint (statePtr c.cpu) (workPtr c.cpu) q →
      (byteView (execute leave v).mem).cells q = (byteView c.cpu.mem).cells q) :
    ∀ j < Discv5.Init.X86_64.extent,
      let q := (returnPC c.cpu) - BitVec.ofNat 64 (Discv5.Init.X86_64.site .build + 5) + BitVec.ofNat 64 j
      (byteView (execute leave v).mem).cells q = (byteView c.cpu.mem).cells q :=
  fun j hj => frame _ (.inl (c.continuation j hj).1) (c.continuation j hj).2


def Published (a : Call l base x) (v : Cpu) :=
  PublicationResult (byteView a.cpu.mem) (byteView (execute leave v).mem) (statePtr a.cpu) ((execute leave v).regs.rax) x a.key

theorem pair (a b : Call l base x) (ea : a.Environment) (eb : b.Environment) (ta tb : Nat)
    (same : Discv5.RecordBuild.X86_64.Public a.cpu b.cpu x a.key b.key) :
    ∃ v w tr xs ys, a.Scheduled ea ta v tr xs ∧ b.Scheduled eb tb w tr ys ∧
      Allowed a.scope xs ∧ Allowed b.scope ys ∧ Published a v ∧ Published b w := by
  obtain ⟨v,w,ts,fields,more,more',obs,left,right,calls,exit⟩ :=
    a.loans.resources.observed b.loans.resources ea eb ta tb same
  have ga := left.guarantees a.loans.resources
  have gb := right.guarantees b.loans.resources
  refine ⟨v,w,_,_,_,⟨⟨ts,fields,more,obs,left,rfl,rfl⟩,
    ga.2.1.1.pc,Call.protect (c := a) (v := v) ga.2.2.1⟩,
    ⟨⟨ts,fields,more',obs,right,report_public calls exit ts fields obs,rfl⟩,
      gb.2.1.1.pc,Call.protect (c := b) (v := w) gb.2.2.1⟩,left.safe a.loans,right.safe b.loans,?_,?_⟩
  · exact (left.guarantees a.loans.resources).1
  · exact (right.guarantees b.loans.resources).1

theorem Published.result {a : Call l base x} {v : Cpu}
    {c : Config} {d : EthLibIdentity.Cryptography.Secp256k1.Fn}
    (h : Published a v) (ok : c.scalar = some d) (input : x = c.record d) (secret : a.key = c.key)
    (bytes : Change.Same (stateAt (byteView a.cpu.mem) (statePtr a.cpu)) (Init.stage c d)) :
    Built c ((execute leave v).regs.rax) (stateAt (byteView (execute leave v).mem) (statePtr a.cpu)) := by
  apply Init.built ok bytes
  rw [← input,← secret]
  exact h

end Discv5.Init.X86_64.Build
