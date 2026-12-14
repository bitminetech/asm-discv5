import ImportedProofs.Discv5ENRDecode.ARM64VerifyConstantsAccess
import ImportedProofs.Discv5ENRDecode.ARM64PowAccess
import ImportedProofs.Secp256k1Verify.ARM64.ComputeScalars

namespace Discv5.ENRDecode.ARM64

open Arm64 Crypto.ARM64.Imported
open Crypto.HMACSHA256.ARM64 (decodedEvents)
open Crypto.P256.PointLoad.ARM64 (FieldOp fieldCode)
open Discv5.Imported.Secp256k1Verify.ARM64

set_option maxRecDepth 18000
set_option maxHeartbeats 7000000

private def sitePrelude (site : Site) (t : State) : List InstructionObservation :=
  decodedEvents site.arguments t ++ [instructionObservation site.branch (runDecoded site.arguments t)]

private theorem sitePreludeReady (site : Site) (t : State) (paint : BitVec 64 → Bool)
    (known : BitVec 64 → Prop) :
    ReplayReady paint known ((sitePrelude site t).map observationAccesses) := by
  apply keccakReadyNoReads
  intro event member
  rcases List.mem_append.mp member with arguments | branch
  · exact wrapperNoRead_events (ops := site.arguments) (by cases site <;> decide +kernel) _ event arguments
  · obtain rfl := List.mem_singleton.mp branch
    exact wrapperNoRead_instruction (op := site.branch) (by cases site <;> decide +kernel) _

private theorem multiplyAccess {initial t : State} {site : Site} {events : List InstructionObservation}
    (kind : site.child = .mul) (pc : t.pc = initial.pc + BitVec.ofNat 64 site.argumentOffset)
    (sp : t.sp = initial.sp - 928#64)
    (modulus : t.readReg64 .x26 = initial.pc + BitVec.ofNat 64 orderRecordOffset)
    (shape : MultiplyTrace site initial.pc t events) (paint : BitVec 64 → Bool) (known : BitVec 64 → Prop)
    (left : availableSpan paint known (initial.sp - 928#64 + BitVec.ofNat 64 site.operand) 32)
    (right : availableSpan paint known (initial.sp - 928#64 + BitVec.ofNat 64 site.other) 32)
    (constants : availableSpan paint known initial.pc 0x1418) :
    ReplayReady paint known (events.map observationAccesses) ∧
    ∀ i < 32, replayWritten known (events.map observationAccesses)
      (initial.sp - 928#64 + BitVec.ofNat 64 site.destination + BitVec.ofNat 64 i) := by
  obtain ⟨trace, replay, eq⟩ := shape
  let entered := site.enter t
  let opening := sitePrelude site t
  let later := replayWritten known (opening.map observationAccesses)
  have regs := site.operands initial.pc t pc
  have leftPtr := regs.first.trans (congrArg (· + BitVec.ofNat 64 site.operand) sp)
  have rightPtr : entered.readReg64 .x2 = initial.sp - 928#64 + BitVec.ofNat 64 site.other := by
    rw [regs.second, kind, sp]
  have tablePtr : entered.readReg64 .x3 = initial.pc + BitVec.ofNat 64 orderRecordOffset := by
    rw [regs.modulus, kind, modulus]
  have leftOk : availableSpan paint later (entered.readReg64 .x1) 32 := leftPtr ▸ availableSpan_after left _
  have rightOk : availableSpan paint later (entered.readReg64 .x2) 32 := rightPtr ▸ availableSpan_after right _
  have tableOk : availableSpan paint later (entered.readReg64 .x3) 40 := by
    rw [tablePtr]
    exact availableSpan_after (availableSpan_slice constants orderRecordOffset 40 (by decide +kernel)) _
  have native := fieldLeafReady .mul entered paint later (by
    intro r i positive upper inside marked
    have h : r = 1#5 ∨ r = 2#5 ∨ r = 3#5 := by
      have : 1 ≤ r.toNat := positive
      bv_omega
    rcases h with rfl | rfl | rfl
    · exact leftOk i inside marked
    · exact rightOk i inside marked
    · exact tableOk i inside marked)
  have traces : events = opening ++ decodedEvents (fieldCode .mul) entered := eq.trans
    (congrArg (opening ++ ·) replay.decoded_events)
  rw [traces, List.map_append, replayReady_append, replayWritten_append]
  refine ⟨⟨sitePreludeReady site t paint known, native.1⟩, ?_⟩
  intro i small
  rw [← sp, ← regs.destination]
  exact native.2 i small

private theorem inverseAccess {initial t : State} {events : List InstructionObservation}
    (pc : t.pc = initial.pc + 0x1cc#64) (sp : t.sp = initial.sp - 928#64)
    (modulus : t.readReg64 .x26 = initial.pc + BitVec.ofNat 64 orderRecordOffset)
    (shape : PowerTrace initial.pc t events) (paint : BitVec 64 → Bool) (known : BitVec 64 → Prop)
    (operand : availableSpan paint known (initial.sp - 928#64 + 736#64) 32)
    (constants : availableSpan paint known initial.pc 0x1418) :
    ReplayReady paint known (events.map observationAccesses) ∧
    ∀ i < 32, replayWritten known (events.map observationAccesses)
      (initial.sp - 928#64 + 640#64 + BitVec.ofNat 64 i) := by
  obtain ⟨invocation, state, eq⟩ := shape
  let opening := sitePrelude .inverse t
  let later := replayWritten known (opening.map observationAccesses)
  have regs := Site.inverse.operands initial.pc t pc
  have reg (r : Reg) : invocation.cpu.readReg64 r = (Site.inverse.enter t).readReg64 r := by
    rw [state]
    rfl
  have first : availableSpan paint later (invocation.cpu.readReg64 .x1) 32 := by
    rw [reg, regs.first, sp]
    exact availableSpan_after operand _
  have exponent : availableSpan paint later (invocation.cpu.readReg64 .x2) 32 := by
    rw [reg, regs.second]
    exact availableSpan_after (availableSpan_slice constants inverseExponentOffset 32 (by decide +kernel)) _
  have table : availableSpan paint later (invocation.cpu.readReg64 .x3) 72 := by
    rw [reg, regs.modulus, show Site.inverse.child = .power from rfl, modulus]
    exact availableSpan_after (availableSpan_slice constants orderRecordOffset 72 (by decide +kernel)) _
  obtain ⟨ready, written⟩ := powInvocationReady invocation paint later first exponent table
  change events = opening ++ invocation.trace at eq
  rw [eq, List.map_append, replayReady_append, replayWritten_append]
  exact ⟨⟨sitePreludeReady .inverse t paint known, ready⟩, fun i fits => by
    rw [← sp, ← show (Site.inverse.enter t).readReg64 .x0 = t.sp + 640#64 from regs.destination, ← reg]
    exact written i fits⟩

private def scalarInputs (site : Site) : List Nat :=
  if site.child = .power then [site.operand] else [site.operand, site.other]

private def scalarAccessOrder (slots : List Nat) : List Site → Bool
  | [] => true
  | site :: rest => (scalarInputs site).all (slots.contains ·) && scalarAccessOrder (site.destination :: slots) rest

private def scalarFinalSlots (slots : List Nat) : List Site → List Nat
  | [] => slots
  | site :: rest => scalarFinalSlots (site.destination :: slots) rest

private theorem scalarCallReady {initial : State} {site : Site} {events : List InstructionObservation}
    (call : ScalarCallTrace initial site events) (paint : BitVec 64 → Bool) (known : BitVec 64 → Prop)
    (operand : ∀ off ∈ scalarInputs site,
      availableSpan paint known (initial.sp - 928#64 + BitVec.ofNat 64 off) 32)
    (image : availableSpan paint known initial.pc 0x1418) :
    ReplayReady paint known (events.map observationAccesses) ∧
    ∀ i < 32, replayWritten known (events.map observationAccesses)
      (initial.sp - 928#64 + BitVec.ofNat 64 site.destination + BitVec.ofNat 64 i) := by
  cases call with
  | multiply kind pc stack _ modulus shape =>
    apply multiplyAccess kind pc stack modulus shape paint known _ _ image
    · apply operand
      simp [scalarInputs, kind]
    · apply operand
      simp [scalarInputs, kind]
  | inverse pc stack _ modulus _ shape =>
    apply inverseAccess pc stack modulus shape paint known _ image
    exact operand 736 (by decide +kernel)

private theorem scalarCallsReady {initial : State} {sites : List Site}
    {events : List InstructionObservation} (calls : ScalarCallsTrace initial sites events)
    (paint : BitVec 64 → Bool) (known : BitVec 64 → Prop) (slots : List Nat)
    (order : scalarAccessOrder slots sites = true)
    (initialized : ∀ off ∈ slots, availableSpan paint known (initial.sp - 928#64 + BitVec.ofNat 64 off) 32)
    (image : availableSpan paint known initial.pc 0x1418) :
    ReplayReady paint known (events.map observationAccesses) ∧
    ∀ off ∈ scalarFinalSlots slots sites,
      availableSpan paint (replayWritten known (events.map observationAccesses))
        (initial.sp - 928#64 + BitVec.ofNat 64 off) 32 := by
  induction calls generalizing known slots with
  | nil => exact ⟨True.intro, initialized⟩
  | @cons site rest before after call _ ih =>
    simp only [scalarAccessOrder, Bool.and_eq_true, List.all_eq_true, List.contains_iff_mem] at order
    obtain ⟨ready, wrote⟩ := scalarCallReady call paint known (fun off h => initialized off (order.1 off h)) image
    let later := replayWritten known (before.map observationAccesses)
    have knownAfter : ∀ off ∈ site.destination :: slots,
        availableSpan paint later (initial.sp - 928#64 + BitVec.ofNat 64 off) 32 := by
      intro off member
      rcases List.mem_cons.mp member with rfl | earlier
      · exact fun i small _ => wrote i small
      · exact availableSpan_after (initialized off earlier) _
    obtain ⟨tailReady, final⟩ := ih later (site.destination :: slots) order.2 knownAfter
      (availableSpan_after image _)
    rw [List.map_append, replayReady_append, replayWritten_append]
    exact ⟨⟨ready, tailReady⟩, final⟩

theorem verifyScalarReady {initial : State} {events : List InstructionObservation}
    (calls : ScalarCallsTrace initial scalarSites events)
    (paint : BitVec 64 → Bool) (known : BitVec 64 → Prop)
    (initialized : ∀ off ∈ [544, 576, 608, 768, 800], availableSpan paint known
      (initial.sp - 928#64 + BitVec.ofNat 64 off) 32)
    (image : availableSpan paint known initial.pc 0x1418) :
    ReplayReady paint known (events.map observationAccesses) ∧
    ∀ off ∈ [672, 704], availableSpan paint (replayWritten known (events.map observationAccesses))
      (initial.sp - 928#64 + BitVec.ofNat 64 off) 32 := by
  obtain ⟨ready, final⟩ := scalarCallsReady calls paint known _ (by decide +kernel) initialized image
  exact ⟨ready, fun off member => final off (by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at member
    rcases member with rfl | rfl <;> decide +kernel)⟩

end Discv5.ENRDecode.ARM64
