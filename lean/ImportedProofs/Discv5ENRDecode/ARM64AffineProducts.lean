import ImportedProofs.Discv5ENRDecode.ARM64ExpandLift

namespace Discv5.ENRDecode.ARM64.Affine

open Arm64
open Crypto.Secp256k1.PointAffine Crypto.Secp256k1.PointAffine.ARM64
open Crypto.ARM64.Imported (InstructionObservation runDecoded instructionObservation)
open Crypto.HMACSHA256.ARM64 (decodedEvents decodedEvents_append)
open Curve (after take_span)

set_option maxHeartbeats 3800000
set_option maxRecDepth 18000

variable {b : BitVec 64} {s u v : State} {mark : BitVec 64 → Bool}
  {known : BitVec 64 → Prop} {es : List InstructionObservation}

theorem product_access (i : ProductIndex) (pc : u.pc = b + BitVec.ofNat 64 (argumentOffset i))
    (left : availableSpan mark known (slotAddress u (product i).left) 32)
    (right : availableSpan mark known (slotAddress u (product i).right) 32)
    (table : availableSpan mark known (u.readReg64 .x21) 40) :
    ReplayReady mark known ((productEvents i u).map observationAccesses) ∧
    availableSpan mark (after known (productEvents i u)) (slotAddress u (product i).output) 32 := by
  let head := decodedEvents (arguments (product i)) u ++ [instructionObservation (jump i) (argumentsRun i u)]
  have none : ReplayReady mark known (head.map observationAccesses) := by
    apply keccakReadyNoReads
    intro e member
    rcases List.mem_append.mp member with arg | call
    · have ok : ∀ j : ProductIndex, (arguments (product j)).all wrapperNoRead = true := by decide +kernel
      exact wrapperNoRead_events (ok i) u e arg
    · rw [List.mem_singleton.mp call]
      rfl
  have entry := product_entry i u pc
  obtain ⟨ready,written⟩ := fieldLeafReady .mul (enteredProduct i u) mark (after known head)
    (by rw [entry.left]; exact availableSpan_after left _)
    (by rw [entry.right]; exact availableSpan_after right _)
    (by rw [entry.modulus]; exact availableSpan_after table _)
  rw [entry.output] at written
  unfold after productEvents
  rw [List.map_append,replayReady_append,replayWritten_append]
  exact ⟨⟨none,ready⟩,fun j hj _ => written j hj⟩

theorem products_access (through : ThroughPower b s u) (controls : ProductControls b u)
    (input : availableSpan mark known (s.readReg64 .x0) 96)
    (inverse : availableSpan mark known u.sp 32)
    (one : availableSpan mark known (u.sp + 32#64) 32)
    (table : availableSpan mark known (modulusTable b).base 104) :
    ReplayReady mark known ((allProductEvents u).map observationAccesses) ∧
    availableSpan mark (after known (allProductEvents u)) (s.readReg64 .x1) 32 ∧
    availableSpan mark (after known (allProductEvents u)) (s.readReg64 .x1 + 32#64) 32 := by
  let u1 := productRun 0 u
  let u2 := productRun 1 u1
  have pool : availableSpan mark known (u.readReg64 .x21) 40 := by
    rw [through.pool]
    exact fun j hj => table j (by omega)
  obtain ⟨first,decoded⟩ := product_access (b := b) 0 through.pc inverse one pool
  have x : availableSpan mark known (u.readReg64 .x20) 32 := by
    rw [through.input]
    exact fun j hj => input j (by omega)
  have y : availableSpan mark known (u.readReg64 .x20 + 32#64) 32 := by
    rw [through.input]
    exact take_span input 32 32 (by decide)
  obtain ⟨second,outX⟩ := product_access (b := b) (u := u1) 1 controls.pc1
    (mark := mark) (known := after known (productEvents 0 u))
    (by rw [controls.frame1.address]; exact availableSpan_after x _)
    (by rw [controls.frame1.address]; exact decoded)
    (by rw [controls.frame1.modulus]; exact availableSpan_after pool _)
  obtain ⟨third,outY⟩ := product_access (b := b) (u := u2) 2 controls.pc2
    (mark := mark) (known := after (after known (productEvents 0 u)) (productEvents 1 u1))
    (by rw [controls.frame2.address]; exact availableSpan_after (availableSpan_after y _) _)
    (by rw [controls.frame2.address]; exact availableSpan_after decoded _)
    (by rw [controls.frame2.modulus]; exact availableSpan_after (availableSpan_after pool _) _)
  rw [controls.frame1.address] at outX
  rw [controls.frame2.address] at outY
  unfold after allProductEvents
  dsimp only
  rw [List.map_append,List.map_append,replayReady_append,replayReady_append,
    replayWritten_append,replayWritten_append,replayWritten_append,← through.output]
  exact ⟨⟨⟨first,second⟩,third⟩,availableSpan_after outX _,outY⟩

end Discv5.ENRDecode.ARM64.Affine
