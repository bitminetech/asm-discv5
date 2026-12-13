import ImportedProofs.Secp256k1PointAdd.ARM64.PublicReturn

namespace Discv5.Imported.Secp256k1PointAdd.ARM64

open Secp256k1PointDouble (Point FieldElement prime montgomeryPoint montgomeryDecode
  prime_positive prime_le_radix residue_reduced b3_reduced b3_decodes montgomery_residue Valid)

open Crypto.Baseline Crypto.ARM64.Imported
open Crypto.ARM64.Linked (LinkedSchedule)
open Crypto.HMACSHA256 (BorrowedNative)

abbrev Environment {base : Word} (inv : Invocation base) :=
  BorrowEnvironment (scopeAt base inv.cpu) (fun _ => True)

structure CallResult {base : Word} (inv : Invocation base) (out : Arm64.State) : Prop where
  returned : Returned inv.cpu out
  output : Output inv out
  frame : ∀ p, (scopeAt base inv.cpu).protected p → ¬ (scopeAt base inv.cpu).exclusive p →
    out.mem.cells p = inv.cpu.mem.cells p

theorem Returned.project {before serial actual : Arm64.State}
    (h : Returned before serial) (cpu : CPUProjection serial = CPUProjection actual) :
    Returned before actual := by
  have eq := locality_state_of_projection serial actual cpu
  have pc := congrArg Arm64.State.pc eq
  have live := congrArg Arm64.State.status eq
  have sp := congrArg Arm64.State.sp eq
  have registers (r : Arm64.Reg) : actual.readReg64 r = serial.readReg64 r := by
    exact (congrArg (fun s : Arm64.State => s.readReg64 r) eq).trans
      ((locality_overlay_read64 _ _ _).trans (by cases r <;> rfl))
  have vectors := congrArg Arm64.State.vregs eq
  have fpsr := congrArg Arm64.State.fpsr eq
  have tls := congrArg Arm64.State.tpidrEl0 eq
  exact ⟨pc.trans h.pc, live.trans h.live, sp.trans h.sp,
    fun i => (registers _).trans (h.registers i),
    ⟨fun r hr => (registers _).trans (h.platform.regs r hr), vectors.trans h.platform.vectors,
      fpsr.trans h.platform.fpsr, tls.trans h.platform.threadPointer⟩⟩

theorem SerialEffect.scheduled {base : Word} {inv : Invocation base}
    {events : List InstructionObservation} {serial : Arm64.State}
    (proof : SerialEffect inv events serial) (env : Environment inv) (tick : Nat) :
    ∃ out, LinkedSchedule (images base) env tick inv.cpu events out ∧ CallResult inv out ∧
      (∀ e ∈ events, e.pc ≠ inv.cpu.readReg64 .lr) ∧
      (∀ e ∈ events, CallAccess (scopeAt base inv.cpu) (observedAccessEvent e)) := by
  obtain ⟨out, schedule, cpu, cells⟩ :=
    proof.run.scheduled env inv.permissions tick inv.cpu rfl (fun _ _ => rfl)
  have output := proof.output.sameDestination fun p inside => cells p (Or.inr (Or.inr inside))
  refine ⟨out, schedule, ⟨proof.returned.project cpu, output, ?_⟩,
    trace_before_return proof.run inv.codeValid inv.returnOutside, proof.run.borrowed_accesses inv.permissions⟩
  intro p held other
  exact (cells p held).symm.trans (proof.frame p (fun h => other (Or.inl h)) (fun h => other (Or.inr h)))

def FirstReturn {base : Word} (inv : Invocation base) (events : List InstructionObservation)
    (out : Arm64.State) : Prop :=
  out.pc = inv.cpu.readReg64 .lr ∧ ∀ e ∈ events, e.pc ≠ inv.cpu.readReg64 .lr

def specification : BorrowedNative where
  State := Arm64.State
  Event := InstructionObservation
  Call := Invocation
  Environment := Environment
  Profile := fun _ => Unit
  scope := fun inv => scopeAt _ inv.cpu
  accesses := fun e => [observedAccessEvent e]
  environmentAccess := fun env => env.event
  permittedEnvironment := fun env tick state => env.accesses tick state trivial
  result := CallResult
  stepBound := fun _ => instructionCount
  scheduled := fun {base} inv env events out =>
    LinkedSchedule (images base) env 0 inv.cpu events out ∧ FirstReturn inv events out
  costed := fun {base} inv env _ events out cost =>
    LinkedSchedule (images base) env 0 inv.cpu events out ∧ FirstReturn inv events out ∧ cost = events.length
  samePublic := SamePublic

theorem baseline_equal : Crypto.Baseline.Stateless.Equal specification.requirements := by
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
    exact ⟨outA, outB, eventsA, eventsA.length, ⟨scheduleA, ⟨resultA.returned.pc, firstA⟩, rfl⟩, ⟨eq.symm ▸ scheduleB, ⟨resultB.returned.pc, eq.symm ▸ firstB⟩, rfl⟩⟩
  · intro base inv env profile events out cost ran
    exact ⟨ran.1, ran.2.1⟩

end Discv5.Imported.Secp256k1PointAdd.ARM64

namespace ARM64.crypto_secp256k1_point_add

def requirements := Discv5.Imported.Secp256k1PointAdd.ARM64.specification.requirements

theorem equal : Crypto.Baseline.Stateless.Equal requirements :=
  Discv5.Imported.Secp256k1PointAdd.ARM64.baseline_equal

end ARM64.crypto_secp256k1_point_add
