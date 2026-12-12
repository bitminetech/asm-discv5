import ImportedProofs.Discv5ChallengeNew.ARM64.PublicWrapper

namespace Discv5.ChallengeNew.ARM64

open Arm64 Crypto.ARM64.Imported
open Crypto.Baseline (AccessEvent)

set_option maxRecDepth 14000
set_option maxHeartbeats 4400000

theorem observed_stages_public {s t : State} {sha calls} {left right : List InstructionObservation}
    (same : PublicInputs s t) (entryL : Entry s sha calls) (entryR : Entry t sha calls)
    (serialL : ObservationStages s sha calls left) (serialR : ObservationStages t sha calls right) :
    publicTrace left = publicTrace right := by
  obtain ⟨a, b, c, d, e, f, g, h, _, _, _, _, _, _, _, _,
    aL, bL, cL, dL, eL, fL, gpL, glL, gmL, lookupL, hpL, hsL, hlL,
    dxL, exL, p0L, p1L, p2L, p3L, p4L, p5L, p6L, p7L, traceL⟩ := serialL.pieces
  obtain ⟨a', b', c', d', e', f', g', h', _, _, _, _, _, _, _, _,
    aR, bR, cR, dR, eR, fR, gpR, glR, gmR, lookupR, hpR, hsR, hlR,
    dxR, exR, p0R, p1R, p2R, p3R, p4R, p5R, p6R, p7R, traceR⟩ := serialR.pieces
  have s0 := setup_public same entryL entryR
  have s1 := endpoint_public same aL aR
  have s2 := first_draw_public same entryL entryR bL bR
  have s3 := protocol_public same cL cR
  have s4 := nonce_public same entryL entryR dL dR dxL dxR
  have s5 := second_draw_public same entryL entryR eL eR exL exR
  have s6 := lookup_public same fL fR
  have sameLookup : g.readReg64 .x0 = g'.readReg64 .x0 := by
    rw [lookupL, lookupR, same.matchIndex]
    unfold nodeAddress tableAddress
    rw [same.stateAddress]
  have lc := choice_public same (by rw [gpL, gpR, same.instructionBase]) sameLookup
  have finishL := lookup_join entryL gmL gpL lookupL
  have finishR := lookup_join entryR gmR gpR lookupR
  have s7 := sequence_public
    (by rw [finishL.1, finishR.1, same.instructionBase])
    (finishL.2.2.2.1.trans glL) (finishR.2.2.2.1.trans glR)
  have s8 := leave_public (by rw [hpL, hpR, same.instructionBase])
    (by rw [hsL, hsR, same.stack]) hlL hlR
  have p0 := p0L.public same (by simp only [senderBytes, senderAddress, same.scratchAddress]) p0R
  have p1 := p1L.public same (by simp only [endpointBytes, endpointAddress, same.scratchAddress]) p1R
  have p2 := p2L.public same p2R
  have p3 := p3L.public same (by rw [same.instructionBase]) p3R
  have p4 := p4L.public same (by simp only [nonceBytes, nonceAddress, same.scratchAddress]) p4R
  have p5 := p5L.public same p5R
  have p6 := p6L.public same entryL entryR p6R
  have p7 := p7L.public same p7R
  simp only [traceL, traceR, publicTrace_append, s0, s1, s2, s3, s4, s5, s6, lc, s7, s8,
    p0, p1, p2, p3, p4, p5, p6, p7]

/-- The PC sequence determines every branch destination through the public
return PC. The access component records which byte addresses each instruction
reads or writes. No byte values are included in this observation. -/
theorem challenge_public {s t outL outR : State} {sha calls}
    {left right : List InstructionObservation}
    (same : PublicInputs s t) (entryL : Entry s sha calls) (entryR : Entry t sha calls)
    (l : CallStages s outL left) (r : CallStages t outR right)
    (verifiedL : TraceVerified s sha left) (verifiedR : TraceVerified t sha right) :
    publicTrace left = publicTrace right ∧ outL.pc = outR.pc := by
  obtain ⟨a, observedL, stageL, grantsL, extraL⟩ := serial_observed_stages entryL
  obtain ⟨b, observedR, stageR, grantsR, extraR⟩ := serial_observed_stages entryR
  have eql := l.path.first_return_trace stageL.path l.ip stageL.ip
    (verifiedL.no_early_return entryL) (grantsL.no_early_return entryL)
  have eqr := r.path.first_return_trace stageR.path r.ip stageR.ip
    (verifiedR.no_early_return entryR) (grantsR.no_early_return entryR)
  refine ⟨?_, l.ip.trans (same.continuation.trans r.ip.symm)⟩
  rw [eql.1, eqr.1]
  exact observed_stages_public same entryL entryR extraL extraR

end Discv5.ChallengeNew.ARM64
