import ImportedProofs.Secp256k1PointAdd.RISCV64.Boundary
import ImportedProofs.Secp256k1PointAdd.RISCV64.UserCertificates
import ImportedProofs.Secp256k1PointAdd.RISCV64.UserReplay
import ImportedProofs.Secp256k1PointAffine.RISCV64.Scheduled
import Proofs.HMACSHA256.BorrowedNative

namespace Discv5.Imported.Secp256k1PointAdd.RISCV64

open Secp256k1PointDouble (Point FieldElement prime montgomeryPoint montgomeryDecode
  prime_positive prime_le_radix residue_reduced b3_reduced b3_decodes montgomery_residue Valid)

set_option maxRecDepth 24000
set_option maxHeartbeats 5000000

open LeanRV64D
open Crypto.RISCV64 (CPU Addr Access BorrowAgreement MemorySchedule memoryEvent)
open Crypto.RISCV64.SailPort (RegisterMachine SystemRegistersAgree)
open Crypto.Baseline (BorrowScope CallAccess AccessEvent EnvironmentAccess)
open Crypto.HMACSHA256 (BorrowedNative)
open Crypto.HMACSHA256.RISCV64 (within_scope)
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
  (List.range stepBound).map env.peer

structure NativeSchedule {base : Addr} (call : NativeCall base) (env : Environment call)
    (events : List (List Access)) (out : CPU × RegisterMachine) : Prop where
  retirements : ∃ asts, UserPeerTrace call.layout call.ordinary call.machine env.peers events asts out.2
  pc : out.1.pc = call.geometry.cpu.reg 1
  first : ∀ group ∈ events, ∀ bytes, group.head? ≠ some (.fetch (call.geometry.cpu.reg 1) bytes)
  count : events.length = stepBound

structure NativeResult {base : Addr} (call : NativeCall base) (out : CPU × RegisterMachine) : Prop where
  result : Result call.geometry call.parent out.1
  state : VirtualState call.layout out.2 out.1
  system : SystemRegistersAgree call.machine out.2
  metadata : RAMFrame call.ordinary call.machine out.2
  permissions : SamePermission call.geometry.cpu out.1

def nativeAccess (events : List Access) : List AccessEvent :=
  (events.flatMap nativeObservation).map memoryEvent

theorem run_linux {base : Addr} (call : NativeCall base) (env : Environment call) :
    ∃ out, NativeSchedule call env (trace call.geometry.cpu) out ∧ NativeResult call out ∧
      ∀ group ∈ trace call.geometry.cpu, ∀ a ∈ nativeAccess group, CallAccess call.parent a := by
  have effect := serial call.geometry
  have loan (group) (seen : group ∈ trace call.geometry.cpu) (a) (hit : a ∈ group) :
      CallAccess call.parent (memoryEvent a) := by
    have owns := effect.replay.borrowed_accesses call.geometry.permissions group seen a hit
    exact ⟨fun p h => call.loan.held p (owns.1 p h),
      fun p h => call.loan.exclusive p (owns.2.1 p h), owns.2.2⟩
  have within := fun group seen a hit => within_scope (loan group seen a hit)
  have loaded := fun r i fit => call.loan.held _ (code_protected call.geometry r i fit)
  have peers : env.peers.length = (trace call.geometry.cpu).length := by
    rw [effect.steps, Environment.peers, List.length_map, List.length_range]
  obtain ⟨actual, final, asts, executed, view, agreement, system, frame, permission⟩ :=
    replay_in_user_mode (user_certificates base) effect.replay call.geometry.loaded env.schedule env.stable
      loaded within call.geometry.codeAligned call.geometry.codeExecutable call.observed call.platform
      call.view (BorrowAgreement.refl _ _) (fun _ _ => rfl) (fun _ => rfl)
      (RAMFrame.refl _ _) 0 env.peers peers
  have result := finish_agrees effect agreement (fun p h => call.loan.held p (.inr (.inr h)))
  refine ⟨(actual, final), ⟨⟨asts, executed⟩, result.pc, trace_before_return call.geometry effect.replay, effect.steps⟩,
    ⟨result, view, system, frame, permission⟩, ?_⟩
  intro group happens access member
  obtain ⟨real, realMember, rfl⟩ := List.mem_map.mp member
  obtain ⟨seen, seenMember, extent⟩ := List.mem_flatMap.mp realMember
  exact executed.native_loan call.observed loan group happens seen seenMember real extent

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
  stepBound _ := stepBound
  scheduled := NativeSchedule
  costed := fun c env _ events out cost => NativeSchedule c env events out ∧ cost = events.length
  samePublic := fun a b => SamePublic a.geometry.cpu b.geometry.cpu

theorem native_equal : Crypto.Baseline.Stateless.Equal specification.requirements := by
  refine specification.equal ?_ ?_ (fun _ => ()) ?_
  · intro base c env
    obtain ⟨out, run, result, owned⟩ := run_linux c env
    exact ⟨out, trace c.geometry.cpu, run, Nat.le_of_eq run.count, result, owned⟩
  · intro base left right envL envR common profile
    obtain ⟨l, one, _, _⟩ := run_linux left envL
    obtain ⟨r, two, _, _⟩ := run_linux right envR
    have same := public_trace common
    exact ⟨l, r, trace left.geometry.cpu, (trace left.geometry.cpu).length,
      ⟨one, rfl⟩, ⟨same.symm ▸ two, rfl⟩⟩
  · intro base c env profile events out cost checked
    exact checked.1

end Discv5.Imported.Secp256k1PointAdd.RISCV64

namespace RISCV64.crypto_secp256k1_point_add

def requirements : Crypto.Baseline.Stateless.Requirements :=
  Discv5.Imported.Secp256k1PointAdd.RISCV64.specification.requirements

theorem equal : Crypto.Baseline.Stateless.Equal requirements :=
  Discv5.Imported.Secp256k1PointAdd.RISCV64.native_equal

end RISCV64.crypto_secp256k1_point_add
