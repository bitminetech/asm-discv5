import Requirements.Discv5RecordBuildRISCV64
import Models.Discv5Init
import ImportedProofs.Secp256k1Sign.InitPublish
import ImportedProofs.Secp256k1Sign.RecordChangeNestedRISCV64

namespace Discv5.Init.RISCV64.Build
open Discv5.RecordBuild
open Discv5.RecordBuild.RISCV64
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
  {schedule : MemorySchedule scope.protected} {c : Nested (Discv5.RecordBuild.RISCV64.linkedAddress l + relative l .sign)}
attribute [local irreducible] RecordBuild.reference signature wire

/-- The executable caller remains shared throughout an inlined RecordBuild run.
    The standalone first-return argument uses a return address outside the
    borrow, which cannot describe executable text in the calling wrapper. -/
def CallerText (scope : BorrowScope) (cpu : CPU) :=
  ∀ j < (Discv5.Init.RISCV64.extent + 2),
    let q := (cpu.reg 1) - BitVec.ofNat 64 (Discv5.Init.RISCV64.site .build + 4) + BitVec.ofNat 64 j
    scope.shared q ∧ ¬footprint (statePtr cpu) (workPtr cpu) q

structure Call (l : LinkLayout) (layout : TranslatedMemory) (p : Placement) (x : Input) where
  cpu : CPU
  entered : RegisterMachine
  key : Vector UInt8 32
  scope : BorrowScope
  authority : Authority
  loaded : ∀ i : Fin (Discv5.RecordBuild.RISCV64.bytes l).length,
    cpu.mem.read8 (Discv5.RecordBuild.RISCV64.linkedAddress l + BitVec.ofNat 64 i.val) = (Discv5.RecordBuild.RISCV64.bytes l)[i.val].toBitVec
  resources : Resources layout p l cpu entered x key (idle scope) authority
  loans : NestedLoans layout p l cpu scope
  continuation : CallerText scope cpu
  exclusive : ∀ i < 2096, scope.exclusive (statePtr cpu + BitVec.ofNat 64 i)
  disjoint : ∀ q, scope.shared q → ¬scope.exclusive q

variable {l : LinkLayout} {layout : TranslatedMemory} {p : Placement} {x : Input}

structure Call.Environment (c : Call l layout p x) where
  peers : Policy layout p
  memory : MemorySchedule c.scope.protected
  rights : ∀ n q, SamePermission q (q.write (memory.advance n q))

def Call.quiet (c : Call l layout p x) : c.Environment :=
  ⟨fun _ => none,idle c.scope,fun _ _ _ => rfl⟩

theorem Call.entry (c : Call l layout p x) (e : c.Environment) :
    Resources layout p l c.cpu c.entered x c.key e.memory c.authority :=
  {c.resources with boundary := {c.resources.boundary with rights := e.rights}}

def Call.Scheduled (c : Call l layout p x) (e : c.Environment) (tick : Nat)
    (v : CPU) (out : RegisterMachine) (trace : List Access) :=
  (∃ ts fields more obs, Observed layout p l c.cpu c.entered x c.key e.memory e.peers tick
    v out ts fields more obs ∧ trace = accesses l v ts fields more obs) ∧
  out.regs.get? .PC = some (c.cpu.reg 1) ∧
  ∀ j < (Discv5.Init.RISCV64.extent + 2),
    let q := (c.cpu.reg 1) - BitVec.ofNat 64 (Discv5.Init.RISCV64.site .build + 4) + BitVec.ofNat 64 j
    (exitState v).mem.cells q = c.cpu.mem.cells q

theorem Call.protect {c : Call l layout p x}
    {v : CPU}
    (frame : ∀ q, c.scope.protected q → ¬footprint (statePtr c.cpu) (workPtr c.cpu) q →
      (exitState v).mem.cells q = c.cpu.mem.cells q) :
    ∀ j < (Discv5.Init.RISCV64.extent + 2),
      let q := (c.cpu.reg 1) - BitVec.ofNat 64 (Discv5.Init.RISCV64.site .build + 4) + BitVec.ofNat 64 j
      (exitState v).mem.cells q = c.cpu.mem.cells q :=
  fun j hj => frame _ (.inl (c.continuation j hj).1) (c.continuation j hj).2


def Published (a : Call l layout p x) (v : CPU) :=
  PublicationResult a.cpu.mem (exitState v).mem (statePtr a.cpu) ((exitState v).reg 10) x a.key

theorem pair (a b : Call l layout p x) (ea : a.Environment) (eb : b.Environment) (ta tb : Nat)
    (same : Discv5.RecordBuild.RISCV64.Public a.cpu b.cpu x a.key b.key) :
    ∃ v w out last trace, a.Scheduled ea ta v out trace ∧ b.Scheduled eb tb w last trace ∧
      Covered layout trace ∧ Published a v ∧ Published b w := by
  obtain ⟨v,w,out,last,ts,fields,more,more',obs,left,right,calls,exit⟩ :=
    (a.entry ea).observed (b.entry eb) ea.peers eb.peers ta tb same
  have equal := accesses_public calls exit ts fields obs
  obtain ⟨va,aa,_⟩ := left.execution.platform
  obtain ⟨vb,ab,_⟩ := right.execution.platform
  have frameA := (left.guarantees (a.entry ea)).2.2.1
  have frameB := (right.guarantees (b.entry eb)).2.2.1
  refine ⟨v,w,out,last,_,⟨⟨ts,fields,more,obs,left,rfl⟩,
    va.regs.pc.trans (congrArg some aa.continuation),Call.protect (c := a) (v := v) frameA⟩,
    ?_,left.nested_safe (a.entry ea) a.loans,?_,?_⟩
  · rw [equal]
    exact ⟨⟨ts,fields,more',obs,right,rfl⟩,
      vb.regs.pc.trans (congrArg some ab.continuation),Call.protect (c := b) (v := w) frameB⟩
  · exact (left.guarantees (a.entry ea)).1
  · exact (right.guarantees (b.entry eb)).1

theorem Published.result {a : Call l layout p x} {v : CPU}
    {c : Config} {d : EthLibIdentity.Cryptography.Secp256k1.Fn}
    (h : Published a v) (ok : c.scalar = some d) (input : x = c.record d) (secret : a.key = c.key)
    (bytes : Change.Same (stateAt a.cpu.mem (statePtr a.cpu)) (Init.stage c d)) :
    Built c ((exitState v).reg 10) (stateAt (exitState v).mem (statePtr a.cpu)) := by
  apply Init.built ok bytes
  rw [← input,← secret]
  exact h

end Discv5.Init.RISCV64.Build
