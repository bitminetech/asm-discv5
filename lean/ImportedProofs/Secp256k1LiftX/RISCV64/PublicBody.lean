import ImportedProofs.Secp256k1LiftX.RISCV64.PublicEntry

namespace Discv5.Imported.Secp256k1LiftX.RISCV64

open Crypto.RISCV64 (CPU Reg Addr Access)
open Crypto.Poly1305.RISCV64 (PublicFlow publicPath)
open Crypto.X25519.Invert.RISCV64 (observations projectAll lift)
open Crypto.P256.PointLoad.ARM64 (FieldOp)

private theorem write_public_cert (site : WriteSite) :
    ((projectAll site.code).bind fun ops => publicPath ops [0, 2, 9, 27]).isSome = true := by
  cases site <;> decide +kernel

theorem WriteSite.public_trace (site : WriteSite) {s t : CPU} (shared : PublicFlow [0, 2, 9, 27] s t) :
    observations site.code s = observations site.code t :=
  fragment_trace shared (write_public_cert site)

theorem public_pointers {s t : CPU} (pc : s.pc = t.pc) (sp : s.reg 2 = t.reg 2)
    (out : s.reg 9 = t.reg 9) (pool : s.reg 27 = t.reg 27) : PublicFlow [0, 2, 9, 27] s t := by
  refine ⟨pc, ?_⟩
  intro r h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl
  · rw [Crypto.RISCV64.reg_zero, Crypto.RISCV64.reg_zero]
  · exact sp
  · exact out
  · exact pool

theorem FieldPointers.public_events {site : CallSite} {a b s t : CPU}
    (left : FieldPointers a s site) (right : FieldPointers b t site) (same : SamePublic a b) (op : FieldOp) :
    site.fieldEvents op s = site.fieldEvents op t := by
  have pc : t.pc = a.pc + BitVec.ofNat 64 site.startOffset := by rw [right.pc, same.pc]
  exact site.public_field_events op left.pc pc (by rw [left.stack, right.stack, same.stack])
    (by rw [left.output, right.output, same.output]) (by rw [left.pool, right.pool, same.pc])

set_option maxRecDepth 24000 in
theorem public_start {a b : CPU} (same : SamePublic a b)
    (ca : EntryResources a) (cb : EntryResources b) (ka : Constants a) (kb : Constants b) :
    startTrace a = startTrace b := by
  have ta := tag_effect a ca.input_not_saved
  have tb := tag_effect b cb.input_not_saved
  obtain ⟨_, _, _, _, sa, pa, _, oa⟩ := coordinate_dispatch (tagged a)
  obtain ⟨_, _, _, _, sb, pb, _, ob⟩ := coordinate_dispatch (tagged b)
  have pub := public_pointers (checked_pc_public same ca cb ka kb)
    (show (checked a).reg 2 = (checked b).reg 2 from sa.trans (ta.stack.trans
      (congrArg (· - 304#64) same.stack |>.trans (tb.stack.symm.trans sb.symm))))
    (show (checked a).reg 9 = (checked b).reg 9 from oa.trans (ta.result.trans
      (same.output.trans (tb.result.symm.trans ob.symm))))
    (show (checked a).reg 27 = (checked b).reg 27 from pa.trans (ta.modulus.trans
      (congrArg (· + 0x1068#64) same.pc |>.trans (tb.modulus.symm.trans pb.symm))))
  unfold startTrace
  rw [public_frame same, public_coordinate same ca cb, WriteSite.input.public_trace pub]

theorem public_radicand {a b : CPU} (same : SamePublic a b)
    (ca : EntryResources a) (cb : EntryResources b) (ka : Constants a) (kb : Constants b)
    (ra : RadicandReady a) (rb : RadicandReady b) : radicandTrace a = radicandTrace b := by
  simp only [radicandTrace, FieldSite.call]
  rw [public_start same ca cb ka kb, ra.encode.public_events rb.encode same FieldSite.encode.op,
    ra.square.public_events rb.square same FieldSite.squareX.op, ra.cube.public_events rb.cube same FieldSite.cube.op,
    ra.add.public_events rb.add same FieldSite.radicand.op]

theorem public_candidate {a b : CPU} (same : SamePublic a b)
    (ca : EntryResources a) (cb : EntryResources b) (ka : Constants a) (kb : Constants b)
    (ra : RadicandReady a) (rb : RadicandReady b) :
    candidateTrace a (ra.power_resources ca ka) = candidateTrace b (rb.power_resources cb kb) := by
  unfold candidateTrace
  rw [public_radicand same ca cb ka kb ra rb, power_public ca cb ka kb ra rb same]

private theorem shared_stack {s t : CPU} (pc : s.pc = t.pc) (sp : s.reg 2 = t.reg 2) :
    PublicFlow [2] s t := by
  refine ⟨pc, ?_⟩
  intro r h
  have equal : r = 2 := by simpa using h
  subst r
  exact sp

theorem SamePublic.root {a b : CPU} (same : SamePublic a b) : validRoot a ↔ validRoot b := by
  unfold validRoot
  rw [same.coordinate]

theorem SamePublic.parity {a b : CPU} (same : SamePublic a b) : parityMatches a ↔ parityMatches b := by
  unfold parityMatches
  rw [same.coordinate, same.tag]

set_option maxRecDepth 30000 in
theorem public_square {a b sa sb : CPU}
    {pa : PowerResources a (computedRadicand a)} {pb : PowerResources b (computedRadicand b)}
    (same : SamePublic a b) (ra : CandidateReady a pa sa) (rb : CandidateReady b pb sb)
    (ga : CandidateChecked a pa sa) (gb : CandidateChecked b pb sb)
    (prior : candidateTrace a pa = candidateTrace b pb) : squareTrace pa sa = squareTrace pb sb := by
  have aPtr : FieldPointers a sa .squareY := ⟨ra.pc, ra.state.stack, ra.state.output, ra.state.pool⟩
  have bPtr : FieldPointers b sb .squareY := ⟨rb.pc, rb.state.stack, rb.state.output, rb.state.pool⟩
  have p : (writtenSquare sa).pc = (writtenSquare sb).pc := by rw [ga.gatePC, gb.gatePC, same.pc]
  have sp : (writtenSquare sa).reg 2 = (writtenSquare sb).reg 2 := by rw [ga.gateSP, gb.gateSP, same.stack]
  have shape : squareCode = compareSquare.map lift ++ [lift rejectSquare] := by decide +kernel
  have gate : observations squareCode (writtenSquare sa) = observations squareCode (writtenSquare sb) := by
    rw [shape]
    exact fragment_then_fetch (shared_stack p sp) (by decide +kernel) (fun _ => rfl)
  simp only [squareTrace, FieldSite.call]
  rw [prior, aPtr.public_events bPtr same FieldSite.squareY.op, gate]

theorem public_valid_pc {a b sa sb : CPU}
    {pa : PowerResources a (computedRadicand a)} {pb : PowerResources b (computedRadicand b)}
    (same : SamePublic a b) (ga : CandidateChecked a pa sa) (gb : CandidateChecked b pb sb) :
    (passedGate sa).pc = (passedGate sb).pc := by
  rw [ga.pc, gb.pc, same.pc]
  by_cases yes : validRoot a
  · rw [if_pos yes, if_pos (same.root.mp yes)]
  · rw [if_neg yes, if_neg (fun h => yes (same.root.mpr h))]

theorem public_parity {a b sa sb : CPU} {ea eb : List (List Access)}
    (same : SamePublic a b) (ya : ParityReady a sa ea) (yb : ParityReady b sb eb)
    {wa : WorkingState a sa ea} {wb : WorkingState b sb eb}
    (pc : sa.pc = sb.pc) (prior : ea = eb) : parityTrace ea sa = parityTrace eb sb := by
  have stores := WriteSite.one.public_trace (wa.public_addresses same wb pc)
  have p : (decodedY sa).pc = (decodedY sb).pc := by rw [ya.gatePC, yb.gatePC, same.pc]
  have sp : (decodedY sa).reg 2 = (decodedY sb).reg 2 := by rw [ya.gateSP, yb.gateSP, same.stack]
  have obs : observations parityCode (decodedY sa) = observations parityCode (decodedY sb) :=
    fragment_then_fetch (shared_stack p sp) (by decide +kernel) (fun _ => rfl)
  simp only [parityTrace, FieldSite.call]
  rw [prior, stores, ya.decode.public_events yb.decode same FieldSite.decode.op, obs]

theorem decision_pc_public {a b sa sb : CPU} {ea eb : List (List Access)}
    (same : SamePublic a b) (ya : ParityReady a sa ea) (yb : ParityReady b sb eb) :
    (parityDecision sa).pc = (parityDecision sb).pc := by
  rw [ya.pc, yb.pc, same.pc]
  by_cases yes : parityMatches a
  · rw [if_pos yes, if_pos (same.parity.mp yes)]
  · rw [if_neg yes, if_neg (fun h => yes (same.parity.mpr h))]

theorem public_sign {a b sa sb : CPU} {ea eb ta tb : List (List Access)}
    (same : SamePublic a b) (ya : ParityReady a sa ea) (yb : ParityReady b sb eb)
    (prior : parityTrace ea sa = parityTrace eb sb) (da : SignTrace a sa ea ta) (db : SignTrace b sb eb tb) :
    ta = tb := by
  cases da with
  | matched yes =>
    cases db with
    | matched => exact prior
    | negate no _ => exact (no (same.parity.mp yes)).elim
  | negate no na =>
    cases db with
    | matched yes => exact (no (same.parity.mpr yes)).elim
    | negate _ nb =>
      have pc := decision_pc_public same ya yb
      simp only [negativeTrace, FieldSite.call]
      rw [prior, WriteSite.zero.public_trace (ya.state.public_addresses same yb.state pc),
        na.public_events nb same FieldSite.negate.op]

end Discv5.Imported.Secp256k1LiftX.RISCV64
