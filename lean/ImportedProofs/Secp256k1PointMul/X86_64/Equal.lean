import ImportedProofs.Secp256k1PointMul.X86_64.Schedule
import ImportedProofs.Secp256k1PointMul.X86_64.WrapperPublic

namespace Discv5.Imported.Secp256k1PointMul.X86_64

open X86 Crypto.Baseline
open Crypto.X86_64 (Event ReportedAccess)
open Crypto.X86_64.Linked (LinkedSchedule)
open Crypto.HMACSHA256 (BorrowedNative)

theorem LoopTrace.public {base : Val} {a b : Invocation base} (same : SamePublic a b)
    {n : Nat} {s t x y : Cpu} {eventsS eventsT : List Event}
    (left : LoopTrace a n s eventsS x) (right : LoopTrace b n t eventsT y) :
    eventsS = eventsT := by
  induction left generalizing t y eventsT with
  | done => cases right; rfl
  | next bound state frontier rest ih =>
    cases right with
    | next _ otherState otherFrontier otherRest =>
      rw [frontier.public otherFrontier same state otherState, ih otherRest]

theorem CallableTrace.public {base : Val} {a b : Invocation base} (same : SamePublic a b)
    {ea eb : List Event} (left : CallableTrace a ea) (right : CallableTrace b eb) : ea = eb := by
  obtain ⟨startA, endA, loopA, walkedA, doneA, pubA, rfl⟩ := left.phases
  obtain ⟨startB, endB, loopB, walkedB, doneB, pubB, rfl⟩ := right.phases
  obtain ⟨publication, unwind⟩ := exit_public same doneA doneB pubA pubB
  rw [entry_public same, walkedA.public same walkedB, publication, unwind]

def FirstReturn {base : Val} (inv : Invocation base) (events : List Event) (out : Cpu) : Prop :=
  out.rip = inv.cpu.mem.readSize .q (link inv.cpu).base ∧
    ∀ e ∈ events, e.1 ≠ inv.cpu.mem.readSize .q (link inv.cpu).base

def NativeSchedule {base : Val} (inv : Invocation base) (env : Peer inv) (events : List Event)
    (out : Cpu) : Prop :=
  LinkedSchedule (familyAt base) inv.authority env 0 inv.cpu events out ∧ FirstReturn inv events out

def specification : BorrowedNative where
  State := Cpu
  Event := Event
  Call := Invocation
  Environment := Peer
  Profile := fun _ => Unit
  scope := fun {base} inv => scopeAt base inv.cpu
  accesses := fun e => [ReportedAccess e.1 e.2.1 e.2.2]
  environmentAccess := fun env => env.event
  permittedEnvironment := fun env => env.permitted
  result := ScheduledResult
  stepBound := fun _ => instructionCount
  scheduled := NativeSchedule
  costed := fun inv env _ events out cost =>
    NativeSchedule inv env events out ∧ cost = events.length
  samePublic := SamePublic

theorem baseline_equal : Stateless.Equal specification.requirements := by
  refine specification.equal ?_ ?_ (fun _ => ()) ?_
  · intro base inv env
    obtain ⟨events, serial, run, steps, proof, _⟩ := callable inv
    obtain ⟨out, schedule, result, first, accesses⟩ := scheduled run proof env 0
    refine ⟨out, events, ⟨schedule, result.returned.pc, first⟩, steps.le, result, ?_⟩
    intro e observed access member
    exact (List.mem_singleton.mp member).symm ▸ accesses e observed
  · intro base a b envA envB same _
    obtain ⟨eventsA, serialA, runA, _, proofA, traceA⟩ := callable a
    obtain ⟨eventsB, serialB, runB, _, proofB, traceB⟩ := callable b
    obtain ⟨outA, scheduleA, resultA, firstA, _⟩ := scheduled runA proofA envA 0
    obtain ⟨outB, scheduleB, resultB, firstB, _⟩ := scheduled runB proofB envB 0
    have sameTrace := traceA.public same traceB
    have left : NativeSchedule a envA eventsA outA := ⟨scheduleA, resultA.returned.pc, firstA⟩
    have right : NativeSchedule b envB eventsB outB := ⟨scheduleB, resultB.returned.pc, firstB⟩
    exact ⟨outA, outB, eventsA, eventsA.length, ⟨left, rfl⟩, ⟨sameTrace.symm ▸ right, rfl⟩⟩
  · intro base inv env profile events out cost ran
    exact ran.1

end Discv5.Imported.Secp256k1PointMul.X86_64

namespace X86_64.crypto_secp256k1_point_mul

def requirements := Discv5.Imported.Secp256k1PointMul.X86_64.specification.requirements

theorem equal : Crypto.Baseline.Stateless.Equal requirements :=
  Discv5.Imported.Secp256k1PointMul.X86_64.baseline_equal

end X86_64.crypto_secp256k1_point_mul
