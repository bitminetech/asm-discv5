import Requirements.Discv5RecordBuildRISCV64
import Models.Discv5RecordChange

namespace Discv5.RecordBuild.RISCV64
open LeanRV64D
open Crypto.Baseline (BorrowScope Authority)
open Crypto.RISCV64 Crypto.RISCV64.SailPort
open Discv5.Copy.RISCV64 (Placement)
open Discv5.Reseed.RISCV64 (TranslatedMemory SamePermission PeerWrite VirtualState NativeEffects)
open Discv5.RISCV64.LinuxRAM (RAMFrame)
set_option maxRecDepth 42000
set_option maxHeartbeats 4000000

variable {layout : TranslatedMemory} {p : Placement} {l : LinkLayout} {state work : Addr}
    {initial s t : CPU} {entered m u : RegisterMachine} {x : Input} {kind : Envelope}
    {tick : Nat} {plan : Policy layout p}


open Crypto.Baseline (BorrowScope Authority)
open Discv5.Hash.RISCV64 (wrappedAddress wrapperFrame keccak_hash_within)
open Discv5.IDSign.RISCV64 (Nested hashImage)
open Discv5.Reseed.RISCV64 (nativeObservation nativeCopyObservation)
variable {sk : Vector UInt8 32} {scope : BorrowScope} {authority : Authority}
  {schedule : MemorySchedule scope.protected} {c : Nested (linkedAddress l + relative l .sign)}
attribute [local irreducible] reference signature wire

structure NestedLoans (layout : TranslatedMemory) (p : Placement) (l : LinkLayout)
    (initial : CPU) (scope : BorrowScope) : Prop where
  visible : Visible layout p
  code : HashVisible layout l
  held : ∀ a, scope.protected a → layout.observed a
  resume : layout.observed (initial.reg 1)

variable {v : CPU} {out : RegisterMachine} {ts fields more obs}
    (h : Observed layout p l initial entered x sk schedule plan tick v out ts fields more obs)
    (entry : Resources layout p l initial entered x sk schedule authority)
    (loans : NestedLoans layout p l initial scope)

include h entry loans

theorem Observed.nested_safe : Covered layout (accesses l v ts fields more obs) := by
  have visible := loans.visible
  cases h with
  | decline _ first start exit =>
    exact Covered.join (Covered.join (start.covered first entry.before visible)
      (by simp [continuing,Covered])) exit.actual.within
  | signed _ sign _ start last =>
    obtain ⟨_,_,_,_,_,_,_,_,_,_,first,built,go,_,digest,call,opening,rfl⟩ := start
    obtain ⟨_,tail,exit⟩ := last
    have front := (((((built.setup.covered.join (built.header.done.covered visible)).join
      built.copy.covered).join (built.body.transfer.covered visible)).join go.covered).join
      (digest.covered entry.images.copy loans.code)).join call.covered
    have signed := sign.covered entry.boundary loans.held
    exact Covered.join (Covered.join (opening.covered first entry.before visible)
      ((front.join signed).join (tail.covered visible))) exit.actual.within

end Discv5.RecordBuild.RISCV64

namespace Discv5.RecordBuild.RISCV64
open LeanRV64D
open Crypto.Baseline (BorrowScope Authority)
open Crypto.RISCV64 Crypto.RISCV64.SailPort
open Discv5.Copy.RISCV64 (Placement)
open Discv5.Reseed.RISCV64 (TranslatedMemory SamePermission PeerWrite VirtualState NativeEffects)
open Discv5.RISCV64.LinuxRAM (RAMFrame)
set_option maxRecDepth 42000
set_option maxHeartbeats 4000000
attribute [local irreducible] reference signature wire

/-- The executable caller remains shared throughout an inlined RecordBuild run.
    The standalone first-return argument uses a return address outside the
    borrow, which cannot describe executable text in the calling wrapper. -/
def CallerText (scope : BorrowScope) (cpu : CPU) :=
  ∀ j < Discv5.RecordChange.RISCV64.bytes.length,
    let q := (cpu.reg 1) - 118 + BitVec.ofNat 64 j
    scope.shared q ∧ ¬footprint (statePtr cpu) (workPtr cpu) q

structure NestedBuild (l : LinkLayout) (layout : TranslatedMemory) (p : Placement) (x : Input) where
  cpu : CPU
  entered : RegisterMachine
  key : Vector UInt8 32
  scope : BorrowScope
  authority : Authority
  loaded : ∀ i : Fin (bytes l).length,
    cpu.mem.read8 (linkedAddress l + BitVec.ofNat 64 i.val) = (bytes l)[i.val].toBitVec
  resources : Resources layout p l cpu entered x key (idle scope) authority
  loans : NestedLoans layout p l cpu scope
  continuation : CallerText scope cpu
  exclusive : ∀ i < 2096, scope.exclusive (statePtr cpu + BitVec.ofNat 64 i)
  disjoint : ∀ q, scope.shared q → ¬scope.exclusive q

variable {l : LinkLayout} {layout : TranslatedMemory} {p : Placement} {x : Input}

structure NestedBuild.Environment (c : NestedBuild l layout p x) where
  peers : Policy layout p
  memory : MemorySchedule c.scope.protected
  rights : ∀ n q, SamePermission q (q.write (memory.advance n q))

def NestedBuild.quiet (c : NestedBuild l layout p x) : c.Environment :=
  ⟨fun _ => none,idle c.scope,fun _ _ _ => rfl⟩

theorem NestedBuild.entry (c : NestedBuild l layout p x) (e : c.Environment) :
    Resources layout p l c.cpu c.entered x c.key e.memory c.authority :=
  {c.resources with boundary := {c.resources.boundary with rights := e.rights}}

def NestedBuild.Scheduled (c : NestedBuild l layout p x) (e : c.Environment) (tick : Nat)
    (v : CPU) (out : RegisterMachine) (trace : List Access) :=
  (∃ ts fields more obs, Observed layout p l c.cpu c.entered x c.key e.memory e.peers tick
    v out ts fields more obs ∧ trace = accesses l v ts fields more obs) ∧
  out.regs.get? .PC = some (c.cpu.reg 1) ∧
  ∀ j < Discv5.RecordChange.RISCV64.bytes.length,
    let q := (c.cpu.reg 1) - 118 + BitVec.ofNat 64 j
    (exitState v).mem.cells q = c.cpu.mem.cells q

theorem NestedBuild.protect {c : NestedBuild l layout p x}
    {v : CPU}
    (frame : ∀ q, c.scope.protected q → ¬footprint (statePtr c.cpu) (workPtr c.cpu) q →
      (exitState v).mem.cells q = c.cpu.mem.cells q) :
    ∀ j < Discv5.RecordChange.RISCV64.bytes.length,
      let q := (c.cpu.reg 1) - 118 + BitVec.ofNat 64 j
      (exitState v).mem.cells q = c.cpu.mem.cells q :=
  fun j hj => frame _ (.inl (c.continuation j hj).1) (c.continuation j hj).2

end Discv5.RecordBuild.RISCV64
