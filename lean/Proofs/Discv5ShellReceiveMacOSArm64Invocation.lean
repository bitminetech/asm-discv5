import Proofs.Discv5ShellReceiveMacOSArm64ResolvedImports
import Proofs.Discv5ShellReceiveMacOSArm64Native

namespace Discv5.ShellReceive.MacOS.ARM64
open Arm64 Discv5.Baseline
open Discv5.ShellNow.ARM64.System (Loaded sitePC)
open Discv5.ShellSockaddr.ARM64 (observe Observation)
open Discv5.ShellReceive.MacOS.Imports

def tailImport (image : Image (BitVec 32)) : Bool := image.callOffset == 924

def invocationInstruction (image : Image (BitVec 32)) : Instr :=
  let off := image.trampoline - (Linked.base + BitVec.ofNat 64 image.callOffset)
  if tailImport image then .b off else .bl off

private def invocationCheck (i : Image (BitVec 32)) : Bool :=
  decide ((i.callOffset / 4) < Linked.words.length ∧ (i.callOffset / 4) * 4 = i.callOffset) &&
    (Linked.words[i.callOffset / 4]?.bind decode == some (invocationInstruction i))

set_option maxRecDepth 5000 in
theorem invocation_checked : armImages.all invocationCheck = true := by decide +kernel

private theorem invocation_slot {i : Image (BitVec 32)} (present : i ∈ armImages) :
    ∃ slot : Slot, slot.val * 4 = i.callOffset ∧
      decode Linked.words[slot.val] = some (invocationInstruction i) := by
  have checked := List.all_eq_true.mp invocation_checked i present
  simp only [invocationCheck, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at checked
  obtain ⟨fits, aligned⟩ := checked.1
  refine ⟨⟨i.callOffset / 4, fits⟩, aligned, ?_⟩
  simpa only [List.getElem?_eq_getElem fits, Option.bind_some] using checked.2

private theorem relocate_displacement (base : Address) (i : Image (BitVec 32)) :
    base + BitVec.ofNat 64 i.callOffset + (i.trampoline - (Linked.base + BitVec.ofNat 64 i.callOffset)) =
      i.trampoline + (base - Linked.base) := by
  simp only [BitVec.sub_eq_add_neg, BitVec.neg_add]
  have canceled : (base + BitVec.ofNat 64 i.callOffset) +
      (i.trampoline + (-Linked.base + -BitVec.ofNat 64 i.callOffset)) =
    (i.trampoline + (base + -Linked.base)) +
      (BitVec.ofNat 64 i.callOffset + -BitVec.ofNat 64 i.callOffset) := by ac_rfl
  rw [canceled, ← BitVec.sub_eq_add_neg (BitVec.ofNat 64 i.callOffset) (BitVec.ofNat 64 i.callOffset),
    BitVec.sub_self, BitVec.add_zero]

def atPlatform (i : Image (BitVec 32)) (exports : String → Address) (beforeStub : State) : State :=
  (beforeStub.writeReg64 (.gpr 16) (exports i.symbol)).setPC (exports i.symbol)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2000000 in
theorem invocation_transfer {base stop : Address} {exports : String → Address} {s : State}
    {i : Image (BitVec 32)} (present : i ∈ armImages)
    (image : Loaded Linked.words base s.mem)
    (mapped : ResolvedImports (base - Linked.base) exports s.mem)
    (slideAligned : (base - Linked.base) &&& 0xfff#64 = 0)
    (pc : s.pc = base + BitVec.ofNat 64 i.callOffset)
    (live : s.status = .Running) (away : s.pc ≠ stop) :
    let ins := invocationInstruction i
    let beforeStub := (linkedProgram base).evalInst ins s
    let out := atPlatform i exports beforeStub
    ∃ trace,
      Segment base stop s [observe ins s] beforeStub ∧
      ImportedExec base (base - Linked.base) i beforeStub trace out ∧ trace.length = 3 ∧
      out.pc = exports i.symbol ∧ out.sp = s.sp ∧ out.mem = s.mem ∧
      out.status = s.status ∧ out.readReg64 .lr =
        (if tailImport i then s.readReg64 .lr else s.pc + 4) := by
  obtain ⟨slot, offset, decoded⟩ := invocation_slot present
  have same : s.pc = sitePC base slot.val := by
    rw [pc, sitePC, Nat.mul_comm, offset]
  let ins := invocationInstruction i
  let beforeStub := (linkedProgram base).evalInst ins s
  have retire : Segment base stop s [observe ins s] beforeStub := linked_step image live away slot same decoded
  have state : beforeStub =
      (if tailImport i then s else s.writeReg64 .lr (s.pc + 4)).setPC
        (i.trampoline + (base - Linked.base)) := by
    simp only [beforeStub, ins, invocationInstruction]
    split <;> simp_all only [Program.evalInst, execInstWithSvc, relocate_displacement] <;> rfl
  have stubLive : beforeStub.status = .Running := by rw [state]; split <;> exact live
  have stubPC : beforeStub.pc = i.trampoline + (base - Linked.base) := by rw [state]; rfl
  have stubMem : beforeStub.mem = s.mem := by rw [state]; split <;> rfl
  have ready : ResolvedImports (base - Linked.base) exports beforeStub.mem := by rwa [stubMem]
  obtain ⟨trace, body, count⟩ := resolved_transfer (base := base) ready present stubLive slideAligned stubPC
  refine ⟨trace, retire, body, count, rfl, ?_, stubMem, ?_, ?_⟩
  · change beforeStub.sp = s.sp
    rw [state]
    split <;> rfl
  · exact stubLive.trans live.symm
  · change ((beforeStub.writeReg64 (.gpr 16) (exports i.symbol)).setPC (exports i.symbol)).readReg64 .lr = _
    rw [state]
    split <;> rfl

theorem native_service_identity {i : Image (BitVec 32)} (present : i ∈ armImages) :
    ∃ service, serviceAt i.callOffset = some service ∧ service.symbol = i.symbol := by
  have mapped := List.all_eq_true.mp services_exact i present
  have symbol := beq_iff_eq.mp mapped
  cases h : serviceAt i.callOffset with
  | none => simp [h] at symbol
  | some svc => exact ⟨svc, rfl, by simpa [h] using symbol⟩

theorem invocation_resume {base stop : Address} {exports : String → Address} {s : State}
    {i : Image (BitVec 32)} (present : i ∈ armImages)
    (image : Loaded Linked.words base s.mem)
    (mapped : ResolvedImports (base - Linked.base) exports s.mem)
    (slideAligned : (base - Linked.base) &&& 0xfff#64 = 0)
    (pc : s.pc = base + BitVec.ofNat 64 i.callOffset)
    (live : s.status = .Running) (away : s.pc ≠ stop) (c : ABICompletion) (memory : Memory) :
    let ins := invocationInstruction i
    let beforeStub := (linkedProgram base).evalInst ins s
    let atAPI := atPlatform i exports beforeStub
    let resumed := nativeReturn c atAPI memory
    ∃ trace service, serviceAt i.callOffset = some service ∧ service.symbol = i.symbol ∧
      Segment base stop s [observe ins s] beforeStub ∧
      ImportedExec base (base - Linked.base) i beforeStub trace atAPI ∧ trace.length = 3 ∧
      atAPI.pc = exports service.symbol ∧
      resumed.pc = (if tailImport i then s.readReg64 .lr else s.pc + 4) ∧
      resumed.sp = s.sp ∧ resumed.status = .Running ∧ resumed.readReg64 .x0 = c.value ∧
      resumed.mem = memory := by
  obtain ⟨trace, caller, imported, count, atAPI, stack, _, status, returnAddress⟩ :=
    invocation_transfer present image mapped slideAligned pc live away
  obtain ⟨service, named, symbol⟩ := native_service_identity present
  have resolved : _ = exports service.symbol := atAPI.trans (congrArg exports symbol).symm
  exact ⟨trace, service, named, symbol, caller, imported, count, resolved, returnAddress, stack,
    status.trans live, rfl, rfl⟩

end Discv5.ShellReceive.MacOS.ARM64
