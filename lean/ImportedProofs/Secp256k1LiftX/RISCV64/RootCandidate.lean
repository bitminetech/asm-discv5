import ImportedProofs.Secp256k1LiftX.RISCV64.Radicand
import ImportedProofs.Secp256k1LiftX.RISCV64.PowerAdmission

namespace Discv5.Imported.Secp256k1LiftX.RISCV64

open Crypto.RISCV64 (CPU Access)
open Crypto.Baseline (Region)
open Crypto.HMACSHA256 (regionSlice regionSlice_valid regionSlice_inside)
open Crypto.P256.ModAdd (Words)
open Crypto.P256.ModAdd.RISCV64 (readLimbs)
open Crypto.P256.ModPow (encodeMont)
open Crypto.P256.ModPow.RISCV64 (input destination exponentInput read_limbs_of_agreement)
open Crypto.X25519.Invert.RISCV64 (observations)

private theorem power_input_pointer {s before : CPU} (g : PowerGeometry s (CallSite.candidate.entered before))
    (entry : EnteredChild .candidate s.pc before (CallSite.candidate.entered before)) :
    (CallSite.candidate.pointers before).2.1 = (FieldSlot.region s (.work 240)).base :=
  entry.left.symm.trans (show (CallSite.candidate.entered before).reg 11 = _ from congrArg Region.base g.radicand)

theorem RadicandReady.power_resources {s : CPU} (r : RadicandReady s) (c : EntryResources s)
    (constants : Constants s) : PowerResources s (computedRadicand s) := by
  let t := computedRadicand s
  have state := r.state
  have g := power_geometry r.pc state.stack state.pool
  have entry : EnteredChild .candidate s.pc t (CallSite.candidate.entered t) := CallSite.candidate.enters r.pc
  refine ⟨r.pc, state.stack, state.pool, c.ready.after state.replay, c.ready.executable.align, c.stackSize,
    c.stackAligned, state.read c.stackRead, state.write c.stackWrite, c.imageRead.extent,
    state.executable c, c.stackImage, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact Discv5.Imported.Secp256k1PointAffine.RISCV64.Readable.slice (state.read c.imageRead) 0x1068 72
      (by decide) (by change 0x1068 + 72 ≤ 0x11f8; decide)
  · exact Discv5.Imported.Secp256k1PointAffine.RISCV64.Readable.slice (state.read c.imageRead) 0x11d8 32
      (by decide) (by change 0x11d8 + 32 ≤ 0x11f8; decide)
  · have same := state.image_limbs c 0x1068 (by change 0x1068 + 32 ≤ 0x11f8; decide)
    exact (congrArg Words.value same).trans constants.modulus
  · have same := state.image_word c (0x1068 + 32) (by change 0x1068 + 32 + 8 ≤ 0x11f8; decide)
    exact (congrArg (fun x : Crypto.RISCV64.Addr => x.toNat) (by
      rw [BitVec.ofNat_add, ← BitVec.add_assoc] at same
      exact same)).trans constants.inverse
  · have same := state.image_limbs c 0x1090 (by change 0x1090 + 32 ≤ 0x11f8; decide)
    have base : (fieldRecord s).base + 40#64 = (FieldSlot.region s (.image 0x1090)).base := by
      change s.pc + 0x1068#64 + 40#64 = s.pc + 0x1090#64
      bv_omega
    rw [base]
    exact (congrArg Words.value same).trans constants.one
  · rw [power_input_pointer g entry]
    change ((FieldSlot.work 240).contents s t).value < prime
    rw [r.value]
    exact Nat.mod_lt _ prime_pos

noncomputable def candidateTrace (s : CPU) (resources : PowerResources s (computedRadicand s)) :
    List (List Access) :=
  radicandTrace s ++ (observations CallSite.candidate.code (computedRadicand s) ++ resources.invocation.trace)

structure CandidateReady (s : CPU) (resources : PowerResources s (computedRadicand s))
    (t : CPU) : Prop where
  state : WorkingState s t (candidateTrace s resources)
  pc : t.pc = s.pc + BitVec.ofNat 64 CallSite.squareY.startOffset
  parity : t.reg 19 = (tagInput s).zeroExtend 64
  x : (FieldSlot.x.contents s t).value = encodeMont prime (coordinateInput s).value
  radicand : ((FieldSlot.work 240).contents s t).value = encodeMont prime (rhs (coordinateInput s).value)
  candidate : ((FieldSlot.work 272).contents s t).value =
    encodeMont prime (rootCandidate (coordinateInput s).value)

attribute [local irreducible] computedRadicand

set_option maxRecDepth 20000 in
set_option maxHeartbeats 5500000 in
theorem compute_candidate {s : CPU} (before : RadicandReady s) (c : EntryResources s)
    (constants : Constants s) :
    ∃ t, CandidateReady s (before.power_resources c constants) t := by
  let b := computedRadicand s
  let resource := before.power_resources c constants
  obtain ⟨t, replay, returned⟩ := power_from_resources resource
  have w := before.state
  have g := power_geometry before.pc w.stack w.pool
  have entry : EnteredChild .candidate s.pc b (CallSite.candidate.entered b) :=
    CallSite.candidate.enters before.pc
  have outside (p : Crypto.RISCV64.Addr)
      (h₁ : ¬ (regionSlice (stackAt s) 0 208).Contains p)
      (h₂ : ¬ (regionSlice (stackAt s) 272 32).Contains p) :
      t.mem.cells p = b.mem.cells p := returned.memory p (g.work ▸ h₁) (g.result ▸ h₂)
  have state : WorkingState s t (candidateTrace s resource) := by
    refine ⟨w.replay.append replay, returned.restoredStack.trans w.stack, returned.output.trans w.output,
      returned.modulus.trans w.pool, ?_, ?_, ?_⟩
    · intro p st out
      refine (outside p ?_ ?_).trans (w.cells p st out)
      · exact fun hit => st (regionSlice_inside _ _ _ c.stackRead.extent (by change 208 ≤ 512; decide) p hit)
      · exact fun hit => st (regionSlice_inside _ _ _ c.stackRead.extent (by change 304 ≤ 512; decide) p hit)
    · intro _ p st out
      refine (outside p ?_ ?_).trans (w.beforePublication rfl p st out)
      · exact fun hit => st (regionSlice_inside _ _ _ c.stackRead.extent (by change 208 ≤ 512; decide) p hit)
      · exact fun hit => st (regionSlice_inside _ _ _ c.stackRead.extent (by change 304 ≤ 512; decide) p hit)
    · intro p save
      refine (outside p ?_ ?_).trans (w.saved p save)
      · exact fun h => Crypto.HMACSHA256.regionSlices_disjoint _ 0 208 400 104 c.stackRead.extent
          (by decide) (by change 504 ≤ 512; decide) p ⟨h, save⟩
      · exact fun h => Crypto.HMACSHA256.regionSlices_disjoint _ 272 32 400 104 c.stackRead.extent
          (by decide) (by change 504 ≤ 512; decide) p ⟨h, save⟩
  refine ⟨t, state, returned.pc, returned.parity.trans before.parity, ?_, ?_, ?_⟩
  · have same : FieldSlot.x.contents s t = FieldSlot.x.contents s b := by
      apply read_limbs_of_agreement _ _ _
      · have x : FieldSlot.x.region s = regionSlice (outputAt s) 0 32 := by
          simp [FieldSlot.region, regionSlice, outputAt]
        rw [x]
        exact regionSlice_valid _ _ _ c.outputRead.extent (by change 32 ≤ 96; decide)
      · change 32 ≤ 32; decide
      · intro p hit
        have away := fun inside => c.stackOutput p ⟨inside, c.x_inside p hit⟩
        exact outside p (fun h => away (regionSlice_inside _ _ _ c.stackRead.extent
          (by change 208 ≤ 512; decide) p h)) (fun h => away (regionSlice_inside _ _ _ c.stackRead.extent
          (by change 304 ≤ 512; decide) p h))
    exact (congrArg Words.value same).trans before.x
  · have same : (FieldSlot.work 240).contents s t = (FieldSlot.work 240).contents s b := by
      apply read_limbs_of_agreement _ _ _ (regionSlice_valid _ _ _ c.stackRead.extent
        (by change 272 ≤ 512; decide)) (by change 32 ≤ 32; decide)
      intro p hit
      apply outside p
      · exact fun h => Crypto.HMACSHA256.regionSlices_disjoint _ 0 208 240 32 c.stackRead.extent
          (by decide) (by change 272 ≤ 512; decide) p ⟨h, hit⟩
      · exact fun h => Crypto.HMACSHA256.regionSlices_disjoint _ 240 32 272 32 c.stackRead.extent
          (by decide) (by change 304 ≤ 512; decide) p ⟨hit, h⟩
    exact (congrArg Words.value same).trans before.value
  · have target : (CallSite.candidate.pointers b).1 = (FieldSlot.region s (.work 272)).base :=
      entry.destination.symm.trans (show (CallSite.candidate.entered b).reg 10 = _ from congrArg Region.base g.result)
    have exp : (CallSite.candidate.pointers b).2.2 = (FieldSlot.region s (.image 0x11d8)).base :=
      entry.right.symm.trans (show (CallSite.candidate.entered b).reg 12 = _ from congrArg Region.base g.exponent)
    have same := returned.result
    have pool : b.reg 27 = (fieldRecord s).base := w.pool
    rw [target, power_input_pointer g entry, exp, pool, resource.fieldValue] at same
    change ((FieldSlot.work 272).contents s t).value = Crypto.P256.ModPow.referenceValue prime
      ((FieldSlot.work 240).contents s b).value ((FieldSlot.image 0x11d8).contents s b).value at same
    have exponent : (FieldSlot.image 0x11d8).contents s b = (FieldSlot.image 0x11d8).contents s s :=
      w.image_limbs c 0x11d8 (by change 0x11d8 + 32 ≤ 0x11f8; decide)
    rw [same, before.value, exponent, constants.exponent, candidate_encoded]

end Discv5.Imported.Secp256k1LiftX.RISCV64
