import ImportedProofs.Secp256k1PointAdd.X86_64.Schedule
import ImportedProofs.Secp256k1PointAdd.X86_64.Public

namespace Discv5.Imported.Secp256k1PointAdd.X86_64

open Secp256k1PointDouble (Point FieldElement prime montgomeryPoint montgomeryDecode
  prime_positive prime_le_radix residue_reduced b3_reduced b3_decodes montgomery_residue Valid)

open X86 Crypto.Baseline
open Crypto.X86_64 (Event ReportedAccess)
open Crypto.X86_64.Linked (LinkedSchedule)
open Crypto.HMACSHA256 (BorrowedNative)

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
  result := CallResult
  stepBound := fun _ => instructionCount
  scheduled := NativeSchedule
  costed := fun inv env _ events out cost =>
    NativeSchedule inv env events out ∧ cost = events.length
  samePublic := SamePublic

theorem baseline_equal : Stateless.Equal specification.requirements := by
  refine specification.equal ?_ ?_ (fun _ => ()) ?_
  · intro base inv env
    obtain ⟨events, serial, proof⟩ := execute_serial inv
    obtain ⟨out, schedule, result, first, accesses⟩ := proof.scheduled env 0
    refine ⟨out, events, ⟨schedule, result.returned.pc, first⟩, proof.steps.le, result, ?_⟩
    intro e observed access member
    exact (List.mem_singleton.mp member).symm ▸ accesses e observed
  · intro base a b envA envB same _
    obtain ⟨eventsA, serialA, proofA⟩ := execute_serial a
    obtain ⟨eventsB, serialB, proofB⟩ := execute_serial b
    obtain ⟨outA, scheduleA, resultA, firstA, _⟩ := proofA.scheduled envA 0
    obtain ⟨outB, scheduleB, resultB, firstB, _⟩ := proofB.scheduled envB 0
    have eq := proofA.public_trace same proofB
    have left : NativeSchedule a envA eventsA outA := ⟨scheduleA, resultA.returned.pc, firstA⟩
    have right : NativeSchedule b envB eventsB outB := ⟨scheduleB, resultB.returned.pc, firstB⟩
    exact ⟨outA, outB, eventsA, eventsA.length, ⟨left, rfl⟩, ⟨eq.symm ▸ right, rfl⟩⟩
  · intro base inv env profile events out cost ran
    exact ran.1

end Discv5.Imported.Secp256k1PointAdd.X86_64

namespace X86_64.crypto_secp256k1_point_add

def requirements := Discv5.Imported.Secp256k1PointAdd.X86_64.specification.requirements

theorem equal : Crypto.Baseline.Stateless.Equal requirements :=
  Discv5.Imported.Secp256k1PointAdd.X86_64.baseline_equal

end X86_64.crypto_secp256k1_point_add
