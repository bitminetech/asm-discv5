import ImportedProofs.Secp256k1PointAffine.ARM64.Equal

namespace Discv5.Imported.Secp256k1PointAffine.ARM64

open Crypto.ARM64.Imported
open Crypto.ARM64.Linked (LinkedSchedule)
open Crypto.AES128CTR.ARM64 (RegisterFrame platformReserved)
open Crypto.Baseline (BorrowScope)
open Crypto.HMACSHA256 (BorrowedNative)
open Crypto.HMACSHA256.ARM64 (decodedEvents_length)
open Discv5.MessageDecrypt.ARM64 (ChildBorrow)

private theorem product_length (site : ProductSite) (s : Arm64.State) :
    (productEvents site s).length = 223 := by
  simp only [productEvents, List.length_append, decodedEvents_length, List.length_cons, List.length_nil]
  cases site <;> decide +kernel

private theorem prefix_length {s : Arm64.State} {parent : BorrowScope} (path : Prefix s parent) :
    (prefixEvents path).length ≤ 115770 := by
  have bound := path.power.trace_bound
  simp only [prefixEvents, List.length_append, decodedEvents_length, List.length_cons, List.length_nil]
  have entryCount : entry.length = 19 := by decide +kernel
  omega

theorem trace_length {s : Arm64.State} {parent : BorrowScope} (path : Prefix s parent)
    (afterPower : Arm64.State) : (trace path afterPower).length ≤ 116670 := by
  simp only [trace, List.length_append, product_length, decodedEvents_length]
  have bound := prefix_length path
  have exitCount : exit.length = 8 := by decide +kernel
  omega

structure Call (base : Word) where
  cpu : Arm64.State
  placement : cpu.pc = base
  entry : WrapperEntry cpu

abbrev Call.Environment {base : Word} (c : Call base) :=
  BorrowEnvironment (executionScope c.cpu) (fun _ => True)

structure CallResult {base : Word} (c : Call base) (done : Arm64.State) : Prop where
  returned : WrapperReturned c.cpu done
  platform : RegisterFrame platformReserved c.cpu done
  output : outputAffine c.cpu done = inputAffine c.cpu
  frame : ∀ p, (executionScope c.cpu).protected p → ¬ (executionScope c.cpu).exclusive p →
    done.mem.cells p = c.cpu.mem.cells p

def specification : BorrowedNative where
  State := Arm64.State
  Event := InstructionObservation
  Call := Call
  Environment := Call.Environment
  Profile := fun _ => Unit
  scope := fun call => executionScope call.cpu
  accesses := fun e => [observedAccessEvent e]
  environmentAccess := fun env => env.event
  permittedEnvironment := fun env tick state => env.accesses tick state trivial
  result := CallResult
  stepBound := fun _ => 116670
  scheduled := fun {base} call env events out => LinkedSchedule (images base) env 0 call.cpu events out
  costed := fun {base} call env _ events out cost =>
    LinkedSchedule (images base) env 0 call.cpu events out ∧ cost = events.length
  samePublic := fun a b => WrapperPublic a.cpu b.cpu

private theorem borrow_self (scope : BorrowScope) : ChildBorrow scope scope :=
  ⟨fun _ held => held, fun _ held => held⟩

theorem baseline_equal : Crypto.Baseline.Stateless.Equal specification.requirements := by
  refine specification.equal ?_ ?_ (fun _ => ()) ?_
  · intro base call env
    obtain ⟨stages⟩ := call.entry.view.functionalStages
    obtain ⟨out, run, owned, returned, platform, output, frame⟩ :=
      call.entry.scheduledStages (borrow_self _) env 0 stages
    rw [call.placement] at run
    refine ⟨out, _, run, trace_length _ _, ⟨returned, platform, output, frame⟩, ?_⟩
    intro e member access which
    exact (List.mem_singleton.mp which).symm ▸ owned e member
  · intro base a b envA envB same _
    obtain ⟨events, outA, outB, proofA, proofB⟩ :=
      WrapperPublic.scheduled_trace same a.entry b.entry (borrow_self _) (borrow_self _) envA envB 0 0
    have runA := proofA.1
    have runB := proofB.1
    rw [a.placement] at runA
    rw [b.placement] at runB
    exact ⟨outA, outB, events, events.length, ⟨runA, rfl⟩, ⟨runB, rfl⟩⟩
  · intro base c env profile events out cost ran
    exact ran.1

end Discv5.Imported.Secp256k1PointAffine.ARM64

namespace ARM64.crypto_secp256k1_point_affine

def requirements := Discv5.Imported.Secp256k1PointAffine.ARM64.specification.requirements

theorem equal : Crypto.Baseline.Stateless.Equal requirements :=
  Discv5.Imported.Secp256k1PointAffine.ARM64.baseline_equal

end ARM64.crypto_secp256k1_point_affine
