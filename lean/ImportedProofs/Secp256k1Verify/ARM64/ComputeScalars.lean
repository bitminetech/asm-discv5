import ImportedProofs.Secp256k1Verify.ARM64.ScalarLocal

namespace Discv5.Imported.Secp256k1Verify.ARM64

open Arm64 (State)
open Crypto.ARM64.Imported
open Crypto.ARM64.Linked (LinkedExecution)
open Crypto.HMACSHA256 (regionSlice regionSlice_subset regionSlices_disjoint stackRegion)

set_option maxRecDepth 90000
set_option maxHeartbeats 9000000

attribute [local irreducible] runDecoded Crypto.P256.ModMul.referenceValue Crypto.P256.ModPow.referenceValue

local instance : Fact (Nat.Prime order) := ⟨order_prime⟩

structure ScalarInputs (values : ScalarSlot → Nat) (r sig hash : Nat) : Prop where
  signatureR : values .signatureR = r
  signatureS : values .signatureS = sig
  digest : values .digest = hash % order
  one : values .one = 1
  radixSquared : values .radixSquared = montgomeryR2

private theorem r2_reduced : montgomeryR2 < order := by decide +kernel
private theorem one_reduced : 1 < order := by decide +kernel

structure ComputedScalars (s t u : State) (r sig hash : Nat) : Prop where
  pc : u.pc = s.pc + 0x258#64
  stack : u.sp = s.sp - 928#64
  live : u.status = .Running
  destination : u.readReg64 .x22 = s.readReg64 .x3
  modulus : u.readReg64 .x26 = s.pc + BitVec.ofNat 64 orderRecordOffset
  scalarG : localScalar u .scalarG = (((hash : ZMod order) * Discv5.Imported.Secp256k1Verify.inverse sig).val)
  scalarQ : localScalar u .scalarQ = (((r : ZMod order) * Discv5.Imported.Secp256k1Verify.inverse sig).val)
  signature : localScalar u .signatureR = r
  frame : BodyFrame s u
  points : ∀ p, (localSlot s 0 192).Contains p → u.mem.cells p = t.mem.cells p

private theorem Entry.outsidePointSlot {s : State} (h : Entry s) (off : Nat)
    (later : 192 ≤ off) (fits : off + 32 ≤ 832) (p : Word) (hp : (localSlot s 0 192).Contains p) :
    ¬ (localSlot s off 32).Contains p := by
  intro hit
  exact regionSlices_disjoint _ 928 192 (928 + off) 32 h.stackGrant.toReadable.valid
    (by omega) (by change 928 + off + 32 ≤ 1856; omega) p ⟨hp, hit⟩

private theorem Entry.outsidePowerStack {s t : State} (h : Entry s) (sp : t.sp = s.sp - 928#64)
    (p : Word) (hp : (localSlot s 0 192).Contains p) :
    ¬ (stackRegion t.sp 160).Contains p := by
  have work : stackRegion t.sp 160 = regionSlice (stack s) 768 160 := by
    rw [sp]
    change (⟨s.sp - 928#64 - 160#64, 160⟩ : Crypto.Baseline.Region) =
      ⟨s.sp - 1856#64 + 768#64, 160⟩
    congr 1
    bv_omega
  rw [work]
  intro hit
  exact regionSlices_disjoint _ 768 160 928 192 h.stackGrant.toReadable.valid
    (by decide) (by decide : 928 + 192 ≤ 1856) p ⟨hit, hp⟩

inductive ScalarCallsTrace (s : State) : List Site → List InstructionObservation → Prop
  | nil : ScalarCallsTrace s [] []
  | cons {site : Site} {sites : List Site} {a b : List InstructionObservation}
      (front : ScalarCallTrace s site a) (tail : ScalarCallsTrace s sites b) :
      ScalarCallsTrace s (site :: sites) (a ++ b)

theorem ScalarCallsTrace.append {s : State} {left right : List Site} {a b : List InstructionObservation}
    (front : ScalarCallsTrace s left a) (back : ScalarCallsTrace s right b) :
    ScalarCallsTrace s (left ++ right) (a ++ b) := by
  induction front with
  | nil => exact back
  | cons head _ ih =>
    rw [List.cons_append, List.append_assoc]
    exact .cons head ih

def scalarSites : List Site := [.encodeS, .inverse, .encodeHash, .scaleHash, .decodeU1, .encodeR, .scaleR, .decodeU2]

private theorem Entry.inversePrefix {s t : State} {events : List InstructionObservation}
    {r sig hash : Nat}
    (h : Entry s) (run : LinkedExecution (images s.pc) s events t) (state : ScalarState s t (localScalar t))
    (pc : t.pc = s.pc + 0x1b8#64) (ready : ScalarInputs (localScalar t) r sig hash) (sBound : sig < order) :
    ∃ tail out, LinkedExecution (images s.pc) s (events ++ tail) out ∧ tail.length ≤ 115978 ∧
      out.pc = s.pc + 0x1e0#64 ∧ ScalarState s out (localScalar out) ∧
      ScalarInputs (localScalar out) r sig hash ∧
      localScalar out .inverse = Crypto.P256.ModPow.referenceValue order
        (Crypto.P256.ModPow.encodeMont order sig) (order - 2) ∧
      (∀ p, (localSlot s 0 192).Contains p → out.mem.cells p = t.mem.cells p) ∧
      ScalarCallsTrace s [.encodeS, .inverse] tail := by
  have r2 : localScalar t ModularStep.encodeS.right < order := by
    change localScalar t .radixSquared < order
    rw [ready.radixSquared]
    exact r2_reduced
  obtain ⟨ta, a, ra, ca, pa, sa, tA⟩ := h.modularLocal run state .encodeS pc r2
  have encoded : localScalar a .scratch = Crypto.P256.ModPow.encodeMont order sig := by
    have result : localScalar a .scratch = Crypto.P256.ModMul.referenceValue order
        (localScalar t .signatureS) (localScalar t .radixSquared) := sa.value
    rw [result, ready.signatureS, ready.radixSquared, encode_mul_each _ sBound]
  have encodedBound : localScalar a .scratch < order := by
    rw [encoded]
    exact encode_lt sig
  obtain ⟨tb, out, rb, cb, pb, sb, tB⟩ := h.inverseLocal ra sa.scalarState pa encodedBound
  have keep (slot : ScalarSlot) (hInv : slot ≠ .inverse) (hScratch : slot ≠ .scratch) :
      localScalar out slot = localScalar t slot := (sb.keeps slot hInv).trans (sa.keeps slot hScratch)
  refine ⟨ta ++ tb, out, ?_, ?_, pb, sb.scalarState,
    ⟨(keep .signatureR (by decide) (by decide)).trans ready.signatureR,
      (keep .signatureS (by decide) (by decide)).trans ready.signatureS,
      (keep .digest (by decide) (by decide)).trans ready.digest,
      (keep .one (by decide) (by decide)).trans ready.one,
      (keep .radixSquared (by decide) (by decide)).trans ready.radixSquared⟩, ?_, ?_, ?_⟩
  · rw [← List.append_assoc]
    exact rb
  · rw [List.length_append]
    exact Nat.add_le_add ca cb
  · rw [sb.value, encoded]
  · intro p hp
    rw [sb.cells p (h.outsidePowerStack sa.scalarState.stack p hp) (h.outsidePointSlot 640 (by decide) (by decide) p hp),
      sa.cells p (h.outsidePointSlot 736 (by decide) (by decide) p hp)]
  · simpa only [List.append_nil] using ScalarCallsTrace.cons tA (.cons tB .nil)

private theorem Entry.hashQuotient {s t : State} {events : List InstructionObservation}
    {r sig hash : Nat} (h : Entry s)
    (run : LinkedExecution (images s.pc) s events t) (state : ScalarState s t (localScalar t))
    (pc : t.pc = s.pc + 0x1e0#64) (ready : ScalarInputs (localScalar t) r sig hash)
    (inv : localScalar t .inverse = Crypto.P256.ModPow.referenceValue order
      (Crypto.P256.ModPow.encodeMont order sig) (order - 2))
    (sPositive : 0 < sig) (sBound : sig < order) :
    ∃ tail out, LinkedExecution (images s.pc) s (events ++ tail) out ∧ tail.length ≤ 669 ∧
      out.pc = s.pc + 0x21c#64 ∧ ScalarState s out (localScalar out) ∧
      ScalarInputs (localScalar out) r sig hash ∧ localScalar out .inverse = localScalar t .inverse ∧
      localScalar out .scalarG = (((hash : ZMod order) * Discv5.Imported.Secp256k1Verify.inverse sig).val) ∧
      (∀ p, (localSlot s 0 192).Contains p → out.mem.cells p = t.mem.cells p) ∧
      ScalarCallsTrace s [.encodeHash, .scaleHash, .decodeU1] tail := by
  have invBound : localScalar t .inverse < order := by
    rw [inv, child_power sig sBound]
    exact encode_lt _
  have r2 : localScalar t ModularStep.encodeHash.right < order := by
    change localScalar t .radixSquared < order
    rw [ready.radixSquared]
    exact r2_reduced
  obtain ⟨tc, c, rc, cc, pcC, sc, tC⟩ := h.modularLocal run state .encodeHash pc r2
  have cinv := sc.keeps .inverse (by decide)
  obtain ⟨td, d, rd, cd, pcD, sd, tD⟩ := h.modularLocal rc sc.scalarState .scaleHash pcC
    (show localScalar c .inverse < order by rw [cinv]; exact invBound)
  have cOne := sc.keeps .one (by decide)
  have dOne := sd.keeps .one (by decide)
  obtain ⟨te, out, re, ce, pcE, se, tE⟩ := h.modularLocal rd sd.scalarState .decodeU1 pcD
    (show localScalar d .one < order by rw [dOne, cOne, ready.one]; exact one_reduced)
  have keep (slot : ScalarSlot) (hG : slot ≠ .scalarG) (hScratch : slot ≠ .scratch) :
      localScalar out slot = localScalar t slot := (se.keeps slot hG).trans ((sd.keeps slot hG).trans (sc.keeps slot hScratch))
  refine ⟨tc ++ td ++ te, out, ?_, ?_, pcE, se.scalarState,
    ⟨(keep .signatureR (by decide) (by decide)).trans ready.signatureR,
      (keep .signatureS (by decide) (by decide)).trans ready.signatureS,
      (keep .digest (by decide) (by decide)).trans ready.digest,
      (keep .one (by decide) (by decide)).trans ready.one,
      (keep .radixSquared (by decide) (by decide)).trans ready.radixSquared⟩, keep .inverse (by decide) (by decide), ?_, ?_, ?_⟩
  · rw [← List.append_assoc, ← List.append_assoc]
    exact re
  · simp only [List.length_append]
    exact Nat.add_le_add (Nat.add_le_add cc cd) ce
  · have vc : localScalar c .scratch = Crypto.P256.ModMul.referenceValue order
        (localScalar t .digest) (localScalar t .radixSquared) := sc.value
    have vd : localScalar d .scalarG = Crypto.P256.ModMul.referenceValue order
        (localScalar c .scratch) (localScalar c .inverse) := sd.value
    have ve : localScalar out .scalarG = Crypto.P256.ModMul.referenceValue order
        (localScalar d .scalarG) (localScalar d .one) := se.value
    rw [ve, vd, vc, cinv, dOne, cOne, ready.digest, ready.radixSquared, inv, ready.one,
      encode_mul_each _ (Nat.mod_lt _ order_positive)]
    exact child_quotient hash sig sPositive sBound
  · intro p hp
    rw [se.cells p (h.outsidePointSlot 672 (by decide) (by decide) p hp),
      sd.cells p (h.outsidePointSlot 672 (by decide) (by decide) p hp),
      sc.cells p (h.outsidePointSlot 736 (by decide) (by decide) p hp)]
  · simpa only [List.append_nil, List.append_assoc] using ScalarCallsTrace.cons tC (.cons tD (.cons tE .nil))

private theorem Entry.rQuotient {s t : State} {events : List InstructionObservation}
    {r sig hash : Nat} (h : Entry s)
    (run : LinkedExecution (images s.pc) s events t) (state : ScalarState s t (localScalar t))
    (pc : t.pc = s.pc + 0x21c#64) (ready : ScalarInputs (localScalar t) r sig hash)
    (inv : localScalar t .inverse = Crypto.P256.ModPow.referenceValue order
      (Crypto.P256.ModPow.encodeMont order sig) (order - 2))
    (rBound : r < order) (sPositive : 0 < sig) (sBound : sig < order) :
    ∃ tail out, LinkedExecution (images s.pc) s (events ++ tail) out ∧ tail.length ≤ 669 ∧
      out.pc = s.pc + 0x258#64 ∧ ScalarState s out (localScalar out) ∧
      localScalar out .signatureR = r ∧ localScalar out .scalarG = localScalar t .scalarG ∧
      localScalar out .scalarQ = (((r : ZMod order) * Discv5.Imported.Secp256k1Verify.inverse sig).val) ∧
      (∀ p, (localSlot s 0 192).Contains p → out.mem.cells p = t.mem.cells p) ∧
      ScalarCallsTrace s [.encodeR, .scaleR, .decodeU2] tail := by
  have invBound : localScalar t .inverse < order := by
    rw [inv, child_power sig sBound]
    exact encode_lt _
  have r2 : localScalar t ModularStep.encodeR.right < order := by
    change localScalar t .radixSquared < order
    rw [ready.radixSquared]
    exact r2_reduced
  obtain ⟨tf, f, rf, cf, pcF, sf, tF⟩ := h.modularLocal run state .encodeR pc r2
  have finv := sf.keeps .inverse (by decide)
  obtain ⟨tg, g, rg, cg, pcG, sg, tG⟩ := h.modularLocal rf sf.scalarState .scaleR pcF
    (show localScalar f .inverse < order by rw [finv]; exact invBound)
  have fOne := sf.keeps .one (by decide)
  have gOne := sg.keeps .one (by decide)
  obtain ⟨ti, out, ri, ci, pcI, si, tI⟩ := h.modularLocal rg sg.scalarState .decodeU2 pcG
    (show localScalar g .one < order by rw [gOne, fOne, ready.one]; exact one_reduced)
  have keep (slot : ScalarSlot) (hQ : slot ≠ .scalarQ) (hScratch : slot ≠ .scratch) :
      localScalar out slot = localScalar t slot := (si.keeps slot hQ).trans ((sg.keeps slot hQ).trans (sf.keeps slot hScratch))
  refine ⟨tf ++ tg ++ ti, out, ?_, ?_, pcI, si.scalarState,
    (keep .signatureR (by decide) (by decide)).trans ready.signatureR, keep .scalarG (by decide) (by decide), ?_, ?_, ?_⟩
  · rw [← List.append_assoc, ← List.append_assoc]
    exact ri
  · simp only [List.length_append]
    exact Nat.add_le_add (Nat.add_le_add cf cg) ci
  · have vf : localScalar f .scratch = Crypto.P256.ModMul.referenceValue order
        (localScalar t .signatureR) (localScalar t .radixSquared) := sf.value
    have vg : localScalar g .scalarQ = Crypto.P256.ModMul.referenceValue order
        (localScalar f .scratch) (localScalar f .inverse) := sg.value
    have vi : localScalar out .scalarQ = Crypto.P256.ModMul.referenceValue order
        (localScalar g .scalarQ) (localScalar g .one) := si.value
    rw [vi, vg, vf, finv, gOne, fOne, ready.signatureR, ready.radixSquared, inv, ready.one, encode_mul_each _ rBound]
    simpa only [Nat.mod_eq_of_lt rBound] using child_quotient r sig sPositive sBound
  · intro p hp
    rw [si.cells p (h.outsidePointSlot 704 (by decide) (by decide) p hp),
      sg.cells p (h.outsidePointSlot 704 (by decide) (by decide) p hp),
      sf.cells p (h.outsidePointSlot 736 (by decide) (by decide) p hp)]
  · simpa only [List.append_nil, List.append_assoc] using ScalarCallsTrace.cons tF (.cons tG (.cons tI .nil))

theorem Entry.computeScalars {s t : State} {events : List InstructionObservation}
    {r sig hash : Nat}
    (h : Entry s) (run : LinkedExecution (images s.pc) s events t) (state : ScalarState s t (localScalar t))
    (pc : t.pc = s.pc + 0x1b8#64) (ready : ScalarInputs (localScalar t) r sig hash)
    (rBound : r < order) (sPositive : 0 < sig) (sBound : sig < order) :
    ∃ tail out, LinkedExecution (images s.pc) s (events ++ tail) out ∧ tail.length ≤ 117316 ∧
      ComputedScalars s t out r sig hash ∧ ScalarCallsTrace s scalarSites tail := by
  obtain ⟨ta, a, ra, ca, pa, sa, ma, invA, faa, aTrace⟩ := h.inversePrefix run state pc ready sBound
  obtain ⟨tb, b, rb, cb, pb, sb, mb, invB, valueG, fbb, bTrace⟩ := h.hashQuotient ra sa pa ma invA sPositive sBound
  obtain ⟨tc, out, rc, cc, pcC, sc, rr, sameG, valueQ, fcc, cTrace⟩ :=
    h.rQuotient rb sb pb mb (invB.trans invA) rBound sPositive sBound
  refine ⟨ta ++ tb ++ tc, out, ?_, ?_, ⟨pcC, sc.stack, sc.live, sc.destination, sc.modulus,
    sameG.trans valueG, valueQ, rr, sc.frame, fun p hp => (fcc p hp).trans ((fbb p hp).trans (faa p hp))⟩, (aTrace.append bTrace).append cTrace⟩
  · rw [← List.append_assoc, ← List.append_assoc]
    exact rc
  · simp only [List.length_append]
    exact Nat.add_le_add (Nat.add_le_add ca cb) cc

end Discv5.Imported.Secp256k1Verify.ARM64
