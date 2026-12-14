import ImportedProofs.Discv5ENRDecode.ARM64PointMulSerialAccess
import ImportedProofs.Discv5ENRDecode.ARM64VerifyScalarPrefix
import ImportedProofs.Secp256k1Verify.ARM64.PointProducts
import ImportedProofs.Secp256k1Verify.ARM64.AddReplay

namespace Discv5.ENRDecode.ARM64

open Arm64 Crypto.ARM64.Imported
open Crypto.HMACSHA256.ARM64 (decodedEvents)
open Discv5.Imported.Secp256k1Verify.ARM64

set_option maxRecDepth 20000
set_option maxHeartbeats 8000000

theorem verifyPointPreludeReady (site : Site) (s : State) (paint : BitVec 64 → Bool)
    (known : BitVec 64 → Prop)
    (arguments : site.arguments.all wrapperNoRead = true) (branch : wrapperNoRead site.branch = true) :
    ReplayReady paint known (((decodedEvents site.arguments s) ++
      [instructionObservation site.branch (runDecoded site.arguments s)]).map observationAccesses) := by
  apply keccakReadyNoReads
  intro ev member
  rcases List.mem_append.mp member with prior | jump
  · exact wrapperNoRead_events arguments s ev prior
  · obtain rfl := List.mem_singleton.mp jump
    exact wrapperNoRead_instruction branch _

theorem verifyProductReady {base : BitVec 64} {product : Product} {s : State}
    {events : List InstructionObservation} (shape : ProductTrace base product s events)
    (pc : s.pc = base + BitVec.ofNat 64 product.site.argumentOffset)
    (paint : BitVec 64 → Bool) (known : BitVec 64 → Prop)
    (point : availableSpan paint known (s.sp + BitVec.ofNat 64 product.site.other) 96)
    (scalar : availableSpan paint known (s.sp + BitVec.ofNat 64 product.site.operand) 32)
    (table : availableSpan paint known (base + 0x1248#64) 72)
    (constant : availableSpan paint known (base + 0x1358#64) 32) :
    ReplayReady paint known (events.map observationAccesses) ∧
    availableSpan paint (replayWritten known (events.map observationAccesses))
      (s.sp + BitVec.ofNat 64 product.site.destination) 96 := by
  obtain ⟨inv, child, out, geometry, call, rfl⟩ := shape
  let site := product.site
  let prelude := decodedEvents site.arguments s ++ [instructionObservation site.branch (runDecoded site.arguments s)]
  let afterPrelude := replayWritten known (prelude.map observationAccesses)
  have regs := site.operands base s pc
  have source : availableSpan paint afterPrelude
      (Discv5.Imported.Secp256k1PointMul.ARM64.source inv.cpu).base 96 := by
    rw [geometry]
    change availableSpan paint afterPrelude ((site.enter s).readReg64 .x2) 96
    have atPoint : (site.enter s).readReg64 .x2 = s.sp + BitVec.ofNat 64 site.other := by
      simpa only [site, product.kind] using regs.second
    rw [atPoint]
    exact availableSpan_after point _
  have factor : availableSpan paint afterPrelude
      (Discv5.Imported.Secp256k1PointMul.ARM64.scalar inv.cpu).base 32 := by
    rw [geometry]
    change availableSpan paint afterPrelude ((site.enter s).readReg64 .x1) 32
    rw [regs.first]
    exact availableSpan_after scalar _
  have r : availableSpan paint afterPrelude
      (Discv5.Imported.Secp256k1PointMul.ARM64.modulus (base + BitVec.ofNat 64 pointMulOffset)).base 72 := by
    change availableSpan paint afterPrelude (base + 0x500#64 + 0xd48#64) 72
    rw [BitVec.add_assoc]
    exact availableSpan_after table _
  have b : availableSpan paint afterPrelude
      (Discv5.Imported.Secp256k1PointMul.ARM64.b3 (base + BitVec.ofNat 64 pointMulOffset)).base 32 := by
    change availableSpan paint afterPrelude (base + 0x500#64 + 0x170#64 + 0xce8#64) 32
    rw [BitVec.add_assoc, BitVec.add_assoc]
    exact availableSpan_after constant _
  obtain ⟨ready, wrote⟩ := pointMulSerialReady call paint afterPrelude source factor r b
  have destination : (Discv5.Imported.Secp256k1PointMul.ARM64.destination inv.cpu).base =
      s.sp + BitVec.ofNat 64 site.destination := by
    rw [geometry]
    exact regs.destination
  change ReplayReady paint known ((prelude ++ child).map observationAccesses) ∧
    availableSpan paint (replayWritten known ((prelude ++ child).map observationAccesses)) _ _
  rw [List.map_append, replayReady_append, replayWritten_append]
  exact ⟨⟨verifyPointPreludeReady site s paint known (by cases product <;> decide)
    (by cases product <;> decide), ready⟩, fun i small _ => by rw [← destination]; exact wrote i small⟩

theorem verifyProductsReady {s a : State} {staged : State} {point}
    {headTrace events : List InstructionObservation} {paint : BitVec 64 → Bool} {known : BitVec 64 → Prop}
    (setup : VerifyScalarPrefix s staged a point headTrace paint known) (shape : ProductsTrace s.pc a events)
    (imageReady : availableSpan paint known (linked s).base 0x1418) :
    let ready := replayWritten known (headTrace.map observationAccesses)
    let start := s.sp - 928#64
    ReplayReady paint ready (events.map observationAccesses) ∧
      availableSpan paint (replayWritten ready (events.map observationAccesses)) (start + 192#64) 96 ∧
      availableSpan paint (replayWritten ready (events.map observationAccesses)) (start + 288#64) 96 := by
  obtain ⟨mid, first, second, trace1, trace2, pc, sp, _, rfl⟩ := shape
  let ready := replayWritten known (headTrace.map observationAccesses)
  have table : availableSpan paint ready (s.pc + 0x1248#64) 72 :=
    availableSpan_after (availableSpan_slice imageReady 0x1248 72 (by decide)) _
  have constant : availableSpan paint ready (s.pc + 0x1358#64) 32 :=
    availableSpan_after (availableSpan_slice imageReady 0x1358 32 (by decide)) _
  have generator : availableSpan paint ready (a.sp + 96#64) 96 := by
    rw [setup.computed.stack]
    have first := setup.generator 96 (by decide)
    have second := setup.generator 128 (by decide)
    have third := setup.generator 160 (by decide)
    have low := availableSpan_join first (by simpa only [BitVec.add_assoc] using second)
    exact availableSpan_join low (by simpa only [BitVec.add_assoc] using third)
  have u1 : availableSpan paint ready (a.sp + 672#64) 32 := by
    rw [setup.computed.stack]
    exact setup.scalars 672 (by decide)
  obtain ⟨firstReady, firstOut⟩ := verifyProductReady trace1 setup.computed.pc paint ready generator u1 table constant
  have key : availableSpan paint (replayWritten ready (first.map observationAccesses)) (mid.sp + 0#64) 96 := by
    rw [sp, setup.computed.stack, BitVec.add_zero]
    exact availableSpan_after setup.key _
  have u2 : availableSpan paint (replayWritten ready (first.map observationAccesses)) (mid.sp + 704#64) 32 := by
    rw [sp, setup.computed.stack]
    exact availableSpan_after (setup.scalars 704 (by decide)) _
  obtain ⟨secondReady, secondOut⟩ := verifyProductReady trace2 pc paint _ key u2
    (availableSpan_after table _) (availableSpan_after constant _)
  dsimp only
  rw [List.map_append, replayReady_append, replayWritten_append]
  rw [setup.computed.stack] at firstOut
  rw [sp, setup.computed.stack] at secondOut
  exact ⟨⟨firstReady, secondReady⟩, availableSpan_after firstOut _, secondOut⟩

theorem verifySumReady {base : BitVec 64} {s : State} {events : List InstructionObservation}
    (shape : SumTrace base s events) (pc : s.pc = base + 0x278#64)
    (paint : BitVec 64 → Bool) (known : BitVec 64 → Prop)
    (generator : availableSpan paint known (s.sp + 192#64) 96)
    (key : availableSpan paint known (s.sp + 288#64) 96)
    (table : availableSpan paint known (base + 0x1248#64) 40)
    (constant : availableSpan paint known (base + 0x1358#64) 32) :
    ReplayReady paint known (events.map observationAccesses) ∧
    availableSpan paint (replayWritten known (events.map observationAccesses)) (s.sp + 384#64) 96 := by
  obtain ⟨inv, child, out, geometry, call, rfl⟩ := shape
  let site := Site.sum
  let prelude := decodedEvents site.arguments s ++ [instructionObservation site.branch (runDecoded site.arguments s)]
  let afterPrelude := replayWritten known (prelude.map observationAccesses)
  have regs := site.operands base s pc
  have left : availableSpan paint afterPrelude (Discv5.Imported.Secp256k1PointAdd.ARM64.source inv.cpu .first).base 96 := by
    rw [geometry]
    change availableSpan paint afterPrelude ((site.enter s).readReg64 .x1) 96
    rw [regs.first]
    exact availableSpan_after generator _
  have right : availableSpan paint afterPrelude (Discv5.Imported.Secp256k1PointAdd.ARM64.source inv.cpu .second).base 96 := by
    rw [geometry]
    change availableSpan paint afterPrelude ((site.enter s).readReg64 .x2) 96
    rw [regs.second]
    exact availableSpan_after key _
  have r : availableSpan paint afterPrelude
      (Discv5.Imported.Secp256k1PointAdd.ARM64.modulus (base + BitVec.ofNat 64 pointAddOffset)).base 40 := by
    change availableSpan paint afterPrelude (base + 0x670#64 + 0xbd8#64) 40
    rw [BitVec.add_assoc]
    exact availableSpan_after table _
  have b : availableSpan paint afterPrelude
      (Discv5.Imported.Secp256k1PointAdd.ARM64.b3 (base + BitVec.ofNat 64 pointAddOffset)).base 32 := by
    change availableSpan paint afterPrelude (base + 0x670#64 + 0xce8#64) 32
    rw [BitVec.add_assoc]
    exact availableSpan_after constant _
  obtain ⟨ready, wrote⟩ := pointAddSerialReady call paint afterPrelude left right r b
  have destination : (Discv5.Imported.Secp256k1PointAdd.ARM64.destination inv.cpu).base = s.sp + 384#64 := by
    rw [geometry]
    exact regs.destination
  change ReplayReady paint known ((prelude ++ child).map observationAccesses) ∧
    availableSpan paint (replayWritten known ((prelude ++ child).map observationAccesses)) _ _
  rw [List.map_append, replayReady_append, replayWritten_append]
  exact ⟨⟨verifyPointPreludeReady site s paint known (by decide) (by decide), ready⟩,
    fun i small _ => by rw [← destination]; exact wrote i small⟩

end Discv5.ENRDecode.ARM64
