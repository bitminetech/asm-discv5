import ImportedProofs.Secp256k1PointMul.RISCV64.Callable
import ImportedProofs.Secp256k1PointMul.RISCV64.UserCertificates
import ImportedProofs.Secp256k1PointMul.RISCV64.UserReplay
import ImportedProofs.Secp256k1PointAffine.RISCV64.Scheduled
import Proofs.HMACSHA256.BorrowedNative

namespace Discv5.Imported.Secp256k1PointMul.RISCV64

set_option maxRecDepth 24000
set_option maxHeartbeats 3500000

open LeanRV64D
open Crypto.RISCV64 (CPU Addr Access BorrowAgreement MemorySchedule memoryEvent Reg)
open Crypto.RISCV64.SailPort (RegisterMachine SystemRegistersAgree)
open Crypto.Baseline (BorrowScope CallAccess AccessEvent EnvironmentAccess)
open Crypto.HMACSHA256 (BorrowedNative)
open Crypto.HMACSHA256.RISCV64 (within_scope FrameSlot frameSlots)
open Discv5.Reseed.RISCV64
open Discv5.RISCV64.LinuxRAM (RAMFrame)
open Secp256k1PointAffine.RISCV64 (ParentBorrow UserPeerTrace)

structure NativeCall (base : Addr) where
  geometry : Invocation base
  machine : RegisterMachine
  parent : BorrowScope
  layout : TranslatedMemory
  ordinary : Addr → Prop
  loan : ParentBorrow (scopeAt base geometry.cpu) parent
  observed : ∀ p, layout.observed p → parent.protected p
  platform : PeerPlatform layout ordinary machine geometry.cpu
  view : VirtualState layout machine geometry.cpu

structure Environment {base : Addr} (c : NativeCall base) where
  schedule : MemorySchedule c.parent.protected
  stable : ∀ n cpu, SamePermission cpu (cpu.write (schedule.advance n cpu))
  peer : Nat → Option (PeerWrite c.layout c.ordinary)
  event : Nat → (CPU × RegisterMachine) → AccessEvent
  permitted : ∀ tick state, EnvironmentAccess c.parent (event tick state)

def Environment.peers {base : Addr} {c : NativeCall base} (env : Environment c) : List (Option (PeerWrite c.layout c.ordinary)) :=
  (List.range instructionCount).map env.peer

structure NativeSchedule {base : Addr} (call : NativeCall base) (env : Environment call)
    (events : List (List Access)) (out : CPU × RegisterMachine) : Prop where
  retirements : ∃ asts, UserPeerTrace call.layout call.ordinary call.machine env.peers events asts out.2
  first : ∀ group ∈ events, ∀ bytes, group.head? ≠ some (.fetch (call.geometry.cpu.reg 1) bytes)
  count : events.length = instructionCount
  returned : out.1.pc = call.geometry.cpu.reg 1

structure NativeResult {base : Addr} (call : NativeCall base) (out : CPU × RegisterMachine) : Prop where
  value : Accumulates (pointAt call.geometry.cpu.mem (source call.geometry.cpu).base) (scalarAt call.geometry.cpu)
    (pointAt out.1.mem (destination call.geometry.cpu).base)
  reduced : Reduced out.1.mem (destination call.geometry.cpu).base
  sp : out.1.reg 2 = call.geometry.cpu.reg 2
  saved : ∀ slot ∈ frameSlots, out.1.reg slot.register = call.geometry.cpu.reg slot.register
  platform : ∀ r : Reg, r = 3#5 ∨ r = 4#5 → out.1.reg r = call.geometry.cpu.reg r
  frame : ∀ p, call.parent.protected p → ¬ (stack call.geometry.cpu).Contains p →
    ¬ (destination call.geometry.cpu).Contains p → out.1.mem.cells p = call.geometry.cpu.mem.cells p
  state : VirtualState call.layout out.2 out.1
  system : SystemRegistersAgree call.machine out.2
  metadata : RAMFrame call.ordinary call.machine out.2
  permissions : SamePermission call.geometry.cpu out.1

def nativeAccess (events : List Access) : List AccessEvent :=
  (events.flatMap nativeObservation).map memoryEvent

theorem run_linux {base : Addr} (call : NativeCall base) (env : Environment call) :
    ∃ events out, NativeSchedule call env events out ∧ NativeResult call out ∧
      (∀ group ∈ events, ∀ a ∈ nativeAccess group, CallAccess call.parent a) ∧ CallableTrace call.geometry events := by
  obtain ⟨events, serial, run, count, result, trace⟩ := callable call.geometry
  have loan (group) (seen : group ∈ events) (a) (hit : a ∈ group) :
      CallAccess call.parent (memoryEvent a) := by
    have owns := run.borrowed_accesses call.geometry.permissions group seen a hit
    exact ⟨fun p h => call.loan.held p (owns.1 p h),
      fun p h => call.loan.exclusive p (owns.2.1 p h), owns.2.2⟩
  have within := fun group seen a hit => within_scope (loan group seen a hit)
  have loaded := fun r i fit => call.loan.held _ (code_protected call.geometry r i fit)
  have peers : env.peers.length = events.length := by
    rw [count, Environment.peers, List.length_map, List.length_range]
  obtain ⟨actual, final, asts, execution, view, agreement, system, frame, permission⟩ :=
    replay_in_user_mode (user_certificates base) run call.geometry.loaded env.schedule env.stable
      loaded within call.geometry.codeAligned call.geometry.codeExecutable call.observed call.platform
      call.view (BorrowAgreement.refl _ _) (fun _ _ => rfl) (fun _ => rfl)
      (RAMFrame.refl _ _) 0 env.peers peers
  have regs (r : Reg) : actual.reg r = serial.reg r := by
    unfold CPU.reg
    rw [← agreement.registers]
  have dest (p : Addr) (h : (destination call.geometry.cpu).Contains p) :
      actual.mem.cells p = serial.mem.cells p :=
    (agreement.memory _ (call.loan.held _ (.inr (.inr h)))).symm
  have val := point_agree call.geometry.destinationValid rfl dest
  refine ⟨events, (actual, final), ⟨⟨asts, execution⟩, trace_before_return call.geometry run, count,
    agreement.pc.symm.trans result.pc⟩, ⟨?_,
    Reduced.congr call.geometry.destinationValid rfl dest result.reduced,
    (regs 2).trans result.sp, fun slot h => (regs _).trans (result.saved slot h),
    fun r h => (regs _).trans (result.platform r h), ?_, view, system, frame, permission⟩, ?_, trace⟩
  · change Accumulates _ _ (pointAt actual.mem (destination call.geometry.cpu).base)
    rw [val]
    exact result.result
  · intro p held noStack noOutput
    exact (agreement.memory p held).symm.trans (result.frame p noStack noOutput)
  · intro group happens access member
    obtain ⟨real, realMember, rfl⟩ := List.mem_map.mp member
    obtain ⟨seen, seenMember, extent⟩ := List.mem_flatMap.mp realMember
    exact execution.native_loan call.observed loan group happens seen seenMember real extent

def specification : BorrowedNative where
  State := CPU × RegisterMachine
  Event := List Access
  Call := NativeCall
  Environment := Environment
  Profile := fun _ => Unit
  scope := fun c => c.parent
  accesses := nativeAccess
  environmentAccess env := env.event
  permittedEnvironment env := env.permitted
  result := NativeResult
  stepBound _ := instructionCount
  scheduled := NativeSchedule
  costed := fun c env _ events out cost => NativeSchedule c env events out ∧ cost = events.length
  samePublic := fun a b => SamePublic a.geometry.cpu b.geometry.cpu

theorem native_equal : Crypto.Baseline.Stateless.Equal specification.requirements := by
  refine specification.equal ?_ ?_ (fun _ => ()) ?_
  · intro base c env
    obtain ⟨events, out, run, result, owned, _⟩ := run_linux c env
    exact ⟨out, events, run, run.count.le, result, owned⟩
  · intro base left right envL envR common _
    obtain ⟨es, l, one, _, _, traceA⟩ := run_linux left envL
    obtain ⟨fs, r, two, _, _, traceB⟩ := run_linux right envR
    have same := traceA.public traceB common
    exact ⟨l, r, es, es.length, ⟨one, rfl⟩, ⟨same.symm ▸ two, rfl⟩⟩
  · intro base c env profile events out cost checked
    exact checked.1

end Discv5.Imported.Secp256k1PointMul.RISCV64

namespace RISCV64.crypto_secp256k1_point_mul

def requirements : Crypto.Baseline.Stateless.Requirements :=
  Discv5.Imported.Secp256k1PointMul.RISCV64.specification.requirements

theorem equal : Crypto.Baseline.Stateless.Equal requirements :=
  Discv5.Imported.Secp256k1PointMul.RISCV64.native_equal

end RISCV64.crypto_secp256k1_point_mul
