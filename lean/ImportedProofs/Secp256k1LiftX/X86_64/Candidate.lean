import ImportedProofs.Secp256k1LiftX.X86_64.PowerCall
import ImportedProofs.Secp256k1LiftX.X86_64.FieldFrame
import ImportedProofs.Secp256k1LiftX.X86_64.ImageValues

namespace Discv5.Imported.Secp256k1LiftX.X86_64

open X86
open Crypto.Baseline (Authority Region)
open Crypto.HMACSHA256 (regionSlice regionSlice_valid regionSlice_subset disjoint_subsets regionSlice_inside)
open Crypto.ARM64.Imported (caller_outside_delta)
open Crypto.X86_64.Linked (LinkedReplay)
open Crypto.X86_64 (savedReg)
open Crypto.P256.ModMul.X86_64 (readLimbs)
open Crypto.P256.ModPow.X86_64
  (initialModulus initialInverse initialOne initialBase initialExp destination
    exponentInput)
open Discv5.Imported.Secp256k1PointAffine.X86_64 (restrictAuthority inverse_value PowerAdmission)

attribute [local irreducible] CallSite.enter Crypto.P256.ModPow.X86_64.Invocation.returned

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 16000 in
theorem Invocation.candidate_child {s t : Cpu} {a : Authority} {trace}
    (h : Invocation s a) (ctx : BodyContext s t) (pc : t.rip = s.rip + 0xdf#64)
    (past : LinkedReplay (family s.rip) (restrictAuthority (scope s) a) s trace t)
    (reduced : initialBase (CallSite.candidate.enter t) < prime) :
    ∃ out events,
      LinkedReplay (family s.rip) (restrictAuthority (scope s) a) t events out ∧
      out.rip = s.rip + 0xf8#64 ∧ BodyContext s out ∧
      out.regs.get .r12 = t.regs.get .r12 ∧
      (readLimbs out.mem (t.regs.get .rsp + 64#64)).value =
        Crypto.P256.ModPow.referenceValue prime (initialBase (CallSite.candidate.enter t)) Secp256k1LiftX.sqrtExponent ∧
      (∀ p, ¬(regionSlice (stackReserve s) 0 184).Contains p →
        ¬(CallSite.candidate.resultRegion s).Contains p → out.mem.read p = t.mem.read p) ∧
      (∃ c : PowerAdmission (Routine.address s.rip .power) (CallSite.candidate.enter t) (restrictAuthority (scope s) a),
        out = c.invocation.returned ∧ events = CallSite.candidate.enterTrace t ++ c.invocation.trace ∧
          initialExp (CallSite.candidate.enter t) = Secp256k1LiftX.sqrtExponent) := by
  let u := CallSite.candidate.enter t
  obtain ⟨called, toChild⟩ := h.restrict.linked_call_exact .candidate ctx pc past
  have path := past.append toChild
  obtain ⟨workspace, link, dst, _, exponent, config⟩ := candidate_layout ctx pc called
  have modulus : initialModulus u = prime := by
    change (readLimbs u.mem (Crypto.P256.ModPow.X86_64.constants u).base).value = prime
    rw [config]
    change (readLimbs u.mem (s.rip + 0x1358#64)).value = prime
    rw [h.image_limbs path (off := 0x1358) (by decide)]
    exact h.modulus
  have inverse : initialInverse u = 0xd838091dd2253531 := by
    change (u.mem.readSize .q ((Crypto.P256.ModPow.X86_64.constants u).base + 32#64)).toNat = _
    rw [config]
    change (u.mem.readSize .q (s.rip + 0x1358#64 + 32#64)).toNat = _
    rw [BitVec.add_assoc]
    change (u.mem.readSize .q (s.rip + 0x1378#64)).toNat = _
    rw [h.image_qword path (off := 0x1378) (by decide)]
    have original := h.inverse
    change (s.mem.readSize .q (s.rip + 0x1358#64 + 32#64)).toNat = _ at original
    simpa only [BitVec.add_assoc, BitVec.reduceAdd] using original
  have one : initialOne u = Crypto.P256.ModPow.encodeMont prime 1 := by
    change (readLimbs u.mem ((Crypto.P256.ModPow.X86_64.constants u).base + 40#64)).value = _
    rw [config]
    change (readLimbs u.mem (s.rip + 0x1358#64 + 40#64)).value = _
    rw [BitVec.add_assoc]
    change (readLimbs u.mem (s.rip + 0x1380#64)).value = _
    rw [h.image_limbs path (off := 0x1380) (by decide)]
    have original := h.montOne
    change (readLimbs s.mem (s.rip + 0x1358#64 + 40#64)).value = _ at original
    simpa only [BitVec.add_assoc, BitVec.reduceAdd] using original
  have exp : initialExp u = Secp256k1LiftX.sqrtExponent := by
    change (readLimbs u.mem (exponentInput u).base).value = _
    rw [exponent]
    change (readLimbs u.mem (s.rip + 0x14c8#64)).value = _
    rw [h.image_limbs path (off := 0x14c8) (by decide)]
    exact h.sqrtExponent
  let admitted := h.restrict.candidate_admission ctx pc called path modulus inverse one reduced
  let c := admitted.invocation
  have back := replay_candidate admitted
  have saves (i : Fin 6) : c.returned.regs.get (savedReg i) = u.regs.get (savedReg i) := c.final_saved i
  refine ⟨c.returned, _, toChild.append back, ?_, ⟨c.returns.live, ?_, ?_, ?_, ?_⟩, ?_, ?_, ?_, ⟨admitted, rfl, rfl, exp⟩⟩
  · exact c.final_pc.trans called.link
  · change (c.returned.regs.get .rsp) = _
    rw [c.final_stack]
    change u.regs.get .rsp + 8#64 = _
    rw [called.stack, BitVec.sub_add_cancel, ctx.stack]
  · exact (saves 0).trans (called.output.trans ctx.output)
  · exact (saves 1).trans (called.input.trans ctx.input)
  · exact (saves 5).trans (called.table.trans ctx.table)
  · exact (saves 2).trans (CallSite.candidate.enter_keeps_tag pc ctx.live
      (h.near 0xde0 (by change _ < 0x14e8; decide)))
  · have value := inverse_value c
    change (readLimbs c.returned.mem (u.regs.get .rdi)).value =
      Crypto.P256.ModPow.referenceValue (initialModulus u) (initialBase u) (initialExp u) at value
    rw [modulus, exp, called.destination] at value
    exact value
  · intro p noFrame noResult
    have outsideStack : ¬(Crypto.P256.ModPow.X86_64.stack u).Contains p := by
      rw [workspace]
      exact fun hit => noFrame (regionSlice_subset _ 0 176 0 184 h.stackRead.extent
        (by decide) (by decide) (by change 184 ≤ 432; decide) p hit)
    have outsideDest : ¬(destination u).Contains p := by
      rw [dst]
      exact noResult
    have returnValid : (Crypto.P256.ModPow.X86_64.returnSlot u).Valid := by
      rw [link]
      exact regionSlice_valid _ _ _ h.stackRead.extent (by change 184 ≤ 432; decide)
    have outsideLink : ¬(Crypto.P256.ModPow.X86_64.returnSlot u).Contains p := by
      rw [link]
      exact fun hit => noFrame (regionSlice_subset _ 176 8 0 184 h.stackRead.extent
        (by decide) (by decide) (by change 184 ≤ 432; decide) p hit)
    have away := caller_outside_delta _ returnValid p outsideLink
    change 8 ≤ (p - u.regs.get .rsp).toNat at away
    rw [called.stack] at away
    exact (c.final_frame p outsideStack outsideDest).trans (called.keeps_byte p away)

end Discv5.Imported.Secp256k1LiftX.X86_64
