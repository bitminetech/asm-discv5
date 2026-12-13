import ImportedProofs.Secp256k1PointAffine.ARM64.WrapperView
import Proofs.AES128CTR.ARM64PlatformFrame
import Proofs.P256ModPow.ARMSystemFrame

namespace Discv5.Imported.Secp256k1PointAffine.ARM64

open Crypto.ARM64.Imported
open Crypto.ARM64.Linked (LinkedExecution LinkedSchedule)
open Crypto.AES128CTR.ARM64 (RegisterFrame platformReserved decoded_register_frame)
open Crypto.Baseline (BorrowScope CallAccess)
open Crypto.HMACSHA256.ARM64 (savedRegister)
open Crypto.ChaCha20.ARM64 (execute)
open Crypto.P256.ModAdd.ARM64 (readLimbs)
open Crypto.Ed25519.PublicKey.ARM64 (PermissionRefines)
open Discv5.MessageDecrypt.ARM64 (ChildBorrow LinkedExecution.schedule_refined)

private theorem outputsAgree {s serial actual : Arm64.State} (h : WrapperEntry s)
    (agreement : PermissionRefines (executionScope s).protected serial.mem actual.mem) :
    outputAffine s serial = outputAffine s actual := by
  unfold outputAffine
  have address (off : Nat) (fits : off + 32 ≤ 64) :
      readLimbs serial.mem ((callOutput s).base + BitVec.ofNat 64 off) =
        readLimbs actual.mem ((callOutput s).base + BitVec.ofNat 64 off) := by
    apply readLimbs_octets_eq
    intro i inside
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]
    have written := caller_region_contains_offset _ h.output.toReadable.valid (off + i)
      (by change _ < 64; omega)
    exact agreement.octets _ (.inr (.inr written))
  have low : readLimbs serial.mem (s.readReg64 .x0) = readLimbs actual.mem (s.readReg64 .x0) := by
    simpa only [callOutput, show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero] using address 0 (by decide)
  have high : readLimbs serial.mem (s.readReg64 .x0 + 32#64) =
      readLimbs actual.mem (s.readReg64 .x0 + 32#64) := address 32 (by decide)
  rw [low, high]

private theorem returnedTransport {s t serial actual : Arm64.State}
    (entry : CPUProjection s = CPUProjection t) (exit : CPUProjection serial = CPUProjection actual)
    (returned : WrapperReturned s serial) : WrapperReturned t actual := by
  have gpr (reg : Arm64.Reg) (u v : Arm64.State) (projection : CPUProjection u = CPUProjection v) :
      u.readReg64 reg = v.readReg64 reg := by
    simpa only [projection_read64] using congrArg (fun q : Arm64.State => q.readReg64 reg) projection
  have stack (u v : Arm64.State) (projection : CPUProjection u = CPUProjection v) : u.sp = v.sp := by
    simpa only [projection_sp] using congrArg Arm64.State.sp projection
  refine ⟨(congrArg Arm64.State.status exit).symm.trans returned.live,
    (stack _ _ exit).symm.trans (returned.stack.trans (stack _ _ entry)),
    (congrArg Arm64.State.pc exit).symm.trans (returned.pc.trans (gpr .lr _ _ entry)), ?_⟩
  intro i
  exact (gpr (savedRegister i.val) _ _ exit).symm.trans
    ((returned.preserved i).trans (gpr (savedRegister i.val) _ _ entry))

private theorem platform_entry {s t u : Arm64.State} (entry : CPUProjection s = CPUProjection t)
    (frame : RegisterFrame platformReserved s u) : RegisterFrame platformReserved t u := by
  have source := (RegisterFrame.refl platformReserved s).of_projection entry
  exact ⟨fun r saved => (frame.regs r saved).trans (source.regs r saved).symm,
    frame.vectors.trans source.vectors.symm, frame.fpsr.trans source.fpsr.symm,
    frame.threadPointer.trans source.threadPointer.symm⟩

private theorem platform_branch (s : Arm64.State) (offset : Word) :
    RegisterFrame platformReserved s (execute (.bl offset) s) := by
  refine ⟨?_, rfl, rfl, rfl⟩
  intro r saved
  have eq : r = 18#5 := BitVec.eq_of_toNat_eq (beq_iff_eq.mp saved)
  subst r
  rfl

private theorem product_platform (site : ProductSite) (s : Arm64.State) :
    RegisterFrame platformReserved s (site.result s) := by
  have prepared := decoded_register_frame platformReserved site.prepare s (by cases site <;> decide +kernel)
  have branch : RegisterFrame platformReserved (site.prepared s) (site.callee s) := platform_branch _ _
  have child := decoded_register_frame platformReserved Crypto.P256.ModMul.ARM64.code (site.callee s)
    (by decide +kernel)
  exact prepared.trans (branch.trans child)

private theorem wrapper_platform {s : Arm64.State} (h : WrapperEntry s) (stages : FunctionalStages h) :
    RegisterFrame platformReserved s (runDecoded exit (exitEntry stages.first.out)) := by
  have enter : RegisterFrame platformReserved s (entryState s) :=
    decoded_register_frame platformReserved entry s (by decide +kernel)
  have jump : RegisterFrame platformReserved (entryState s) (powerEntry s) := platform_branch _ _
  have projected : CPUProjection h.prefix.power.cpu = CPUProjection (powerEntry s) := by
    rw [h.prefix.admitted]
    exact powerView_projection _ _
  have power : RegisterFrame platformReserved (powerEntry s) stages.first.out :=
    platform_entry projected (h.prefix.power.system_frame.of_projection stages.first.outcome.cpu)
  have first := enter.trans (jump.trans power)
  have x := product_platform .xProduct stages.first.out
  have xx := product_platform .xDecode (xDecodeEntry stages.first.out)
  have y := product_platform .yProduct (yProductEntry stages.first.out)
  have yy := product_platform .yDecode (yDecodeEntry stages.first.out)
  have done := decoded_register_frame platformReserved exit (exitEntry stages.first.out) (by decide +kernel)
  exact first.trans (x.trans (xx.trans (y.trans (yy.trans done))))

attribute [local irreducible] exitEntry runDecoded

def ScheduledResult (s : Arm64.State) {parent : BorrowScope}
    (env : BorrowEnvironment parent (fun _ => True)) (tick : Nat)
    (events : List InstructionObservation) (done : Arm64.State) : Prop :=
  LinkedSchedule (images s.pc) env tick s events done ∧
  (∀ e ∈ events, CallAccess (executionScope s) (observedAccessEvent e)) ∧
  WrapperReturned s done ∧ RegisterFrame platformReserved s done ∧
  outputAffine s done = inputAffine s ∧
  (∀ p, parent.protected p → ¬ (executionScope s).exclusive p → done.mem.cells p = s.mem.cells p)

theorem WrapperEntry.scheduledStages {s : Arm64.State} (h : WrapperEntry s)
    {parent : BorrowScope} (loans : ChildBorrow parent (executionScope s))
    (env : BorrowEnvironment parent (fun _ => True)) (tick : Nat)
    (stages : FunctionalStages h.view) :
    ∃ done, ScheduledResult s env tick (trace h.view.prefix stages.first.out) done := by
  let serial := runDecoded exit (exitEntry stages.first.out)
  have run : LinkedExecution (images s.pc) (wrapperView s) _ serial := whole_replay stages.first stages.grants
  have outcome : outputAffine s serial = inputAffine s := stages.output
  have abi : WrapperReturned (wrapperView s) serial := h.view.returnABI stages.first stages.grants stages.exitGrants
  have entryCPU := wrapperView_projection s
  have initial := h.executionRefines
  have permissions := wrapperView_permissions s
  obtain ⟨actualOut, schedule, exitCPU, exitPermissions, frame⟩ :=
    Discv5.MessageDecrypt.ARM64.LinkedExecution.schedule_refined run loans env permissions tick s entryCPU initial
  have returned := returnedTransport entryCPU exitCPU abi
  have platform := platform_entry entryCPU ((wrapper_platform h.view stages).of_projection exitCPU)
  have output := (outputsAgree h exitPermissions).symm.trans outcome
  exact ⟨actualOut, schedule, run.borrowed_accesses permissions, returned, platform, output, frame⟩

theorem WrapperEntry.scheduledReplay {s : Arm64.State} (h : WrapperEntry s)
    {parent : BorrowScope} (loans : ChildBorrow parent (executionScope s))
    (env : BorrowEnvironment parent (fun _ => True)) (tick : Nat) :
    ∃ (events : List InstructionObservation) (done : Arm64.State),
      ScheduledResult s env tick events done := by
  obtain ⟨stages⟩ := h.view.functionalStages
  obtain ⟨done, proof⟩ := h.scheduledStages loans env tick stages
  exact ⟨_, done, proof⟩

end Discv5.Imported.Secp256k1PointAffine.ARM64
