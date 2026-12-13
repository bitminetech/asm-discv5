import ImportedProofs.Secp256k1PointAffine.RISCV64.Bounds
import Proofs.HMACSHA256.BorrowedNative

namespace Discv5.Imported.Secp256k1PointAffine.RISCV64

open Crypto.RISCV64 (CPU Addr Access MemorySchedule memoryEvent)
open Crypto.RISCV64.Linked (Scheduled)
open Crypto.Baseline (BorrowScope AccessEvent EnvironmentAccess)
open Crypto.HMACSHA256 (BorrowedNative)

structure Call (base : Addr) where
  cpu : CPU
  parent : BorrowScope
  pc : cpu.pc = base
  entry : WrapperEntry cpu
  loan : ParentBorrow (scope cpu) parent

structure Environment {base : Addr} (c : Call base) where
  schedule : MemorySchedule c.parent.protected
  event : Nat → CPU → AccessEvent
  permitted : ∀ tick state, EnvironmentAccess c.parent (event tick state)

def specification : BorrowedNative where
  State := CPU
  Event := List Access
  Call := Call
  Environment := Environment
  Profile := fun _ => Unit
  scope := fun c => c.parent
  accesses := List.map memoryEvent
  environmentAccess env := env.event
  permittedEnvironment env tick state := env.permitted tick state
  result := fun c out => Result c.cpu out c.parent
  stepBound _ := stepBound
  scheduled := fun {base} c env events out => Scheduled (familyAt base) env.schedule 0 c.cpu events out
  costed := fun {base} c env _ events out cost =>
    Scheduled (familyAt base) env.schedule 0 c.cpu events out ∧ cost = events.length
  samePublic := fun s t => SamePublic s.cpu t.cpu

theorem baseline_equal : Crypto.Baseline.Stateless.Equal specification.requirements := by
  refine specification.equal ?_ ?_ (fun _ => ()) ?_
  · intro base c env
    obtain ⟨states, _, out, run, result, access⟩ := scheduled c.entry c.loan env.schedule 0
    rw [c.pc] at run
    refine ⟨out, states.trace c.entry.scoped, run, states.trace_bound c.entry.scoped, result, ?_⟩
    intro e he a ha
    obtain ⟨accessed, seen, rfl⟩ := List.mem_map.mp ha
    exact access e he accessed seen
  · intro base a b envA envB same _
    obtain ⟨events, outA, outB, runA, _, runB, _, _, _⟩ :=
      equal a.entry b.entry same a.loan b.loan envA.schedule envB.schedule 0 0
    rw [a.pc] at runA
    rw [b.pc] at runB
    exact ⟨outA, outB, events, events.length, ⟨runA, rfl⟩, ⟨runB, rfl⟩⟩
  · intro base c env profile events out cost checked
    exact checked.1

end Discv5.Imported.Secp256k1PointAffine.RISCV64

namespace RISCV64.crypto_secp256k1_point_affine

def requirements : Crypto.Baseline.Stateless.Requirements :=
  Discv5.Imported.Secp256k1PointAffine.RISCV64.specification.requirements

theorem equal : Crypto.Baseline.Stateless.Equal requirements :=
  Discv5.Imported.Secp256k1PointAffine.RISCV64.baseline_equal

end RISCV64.crypto_secp256k1_point_affine
