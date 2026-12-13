import ImportedProofs.Secp256k1LiftX.RISCV64.PublicBody

namespace Discv5.Imported.Secp256k1LiftX.RISCV64

open Crypto.RISCV64 (CPU Addr Access)
open Crypto.RISCV64.Linked (Replay)
open Crypto.X25519.Invert.RISCV64 (observations)
open Crypto.Kzg.FrFromDigest (digestWords)
open Crypto.P256.PointLoad.RISCV64 (modulusWordsAt)

def SerialPair (a b : CPU) : Prop :=
  ∃ events left right, Replay (images a.pc) a events left ∧ Replay (images b.pc) b events right ∧
    SerialResult a left ∧ SerialResult b right ∧ events.length ≤ stepBound

private theorem encoded_answer {s : CPU} (tag : recognizedTag (tagInput s))
    (bound : (coordinateInput s).value < prime) :
    ((tagInput s).toNat = 2 ∨ (tagInput s).toNat = 3) ∧ (coordinateInput s).value < prime :=
  ⟨(recognized_nat _).mp tag, bound⟩

private theorem bad_tag_answer {s : CPU} (bad : ¬recognizedTag (tagInput s)) : representedInput s = none := by
  unfold representedInput
  rw [invalid_encoding _ _ (fun h => bad ((recognized_nat _).mpr h.1))]
  rfl

private theorem bad_range_answer {s : CPU} (bad : ¬(coordinateInput s).value < prime) :
    representedInput s = none := by
  unfold representedInput
  rw [invalid_encoding _ _ (fun h => bad h.2)]
  rfl

private theorem reject_compare {s : CPU} (c : EntryResources s) (k : Constants s)
    (bad : ¬(coordinateInput s).value < prime) :
    ¬ (digestWords (tagged s).mem ((tagged s).reg 18 + 1#64)).value < (modulusWordsAt (tagged s)).value := by
  rwa [c.tagged_x, c.tagged_modulus, k.modulus]

private theorem tag_pair {a b : CPU} (shared : SamePublic a b)
    (ca : EntryResources a) (cb : EntryResources b)
    (badA : ¬ recognizedTag (tagInput a)) : SerialPair a b := by
  have badB : ¬ recognizedTag (tagInput b) := fun h => badA (shared.tag ▸ h)
  obtain ⟨la, ea⟩ := malformed_tag_replay a ca.ready ca.frame ca.input_not_saved ca.linkEven badA
  obtain ⟨lb, eb⟩ := malformed_tag_replay b cb.ready cb.frame cb.input_not_saved cb.linkEven badB
  have sp : (tagged a).reg 2 = (tagged b).reg 2 := by
    rw [(tag_effect a ca.input_not_saved).stack, (tag_effect b cb.input_not_saved).stack, shared.stack]
  have traces : frameTrace a ++ observations leaveCode (tagged a) =
      frameTrace b ++ observations leaveCode (tagged b) := by
    rw [public_frame shared, public_exit (tagged_pc_public shared ca cb) sp]
  exact ⟨_, _, _, la, traces ▸ lb, rejected_result ca ea (bad_tag_answer badA),
    rejected_result cb eb (bad_tag_answer badB), bare_exit_bound a⟩

private theorem range_pair {a b : CPU} (shared : SamePublic a b)
    (ca : EntryResources a) (cb : EntryResources b) (ka : Constants a) (kb : Constants b)
    (tagA : recognizedTag (tagInput a)) (badA : ¬(coordinateInput a).value < prime) : SerialPair a b := by
  have badB : ¬ (coordinateInput b).value < prime := fun h => badA (shared.coordinate ▸ h)
  have tagB : recognizedTag (tagInput b) := shared.tag ▸ tagA
  obtain ⟨la, ea⟩ := out_of_range_replay a ca.ready ca.frame ca.coordinate ca.input_not_saved ca.linkEven tagA
    (reject_compare ca ka badA)
  obtain ⟨lb, eb⟩ := out_of_range_replay b cb.ready cb.frame cb.coordinate cb.input_not_saved cb.linkEven tagB
    (reject_compare cb kb badB)
  have sp : (checked a).reg 2 = (checked b).reg 2 := by
    change (Crypto.P256.ModPow.RISCV64.run coordinateCode (tagged a)).reg 2 =
      (Crypto.P256.ModPow.RISCV64.run coordinateCode (tagged b)).reg 2
    rw [(coordinate_dispatch (tagged a)).2.2.2.2.1, (coordinate_dispatch (tagged b)).2.2.2.2.1,
      (tag_effect a ca.input_not_saved).stack, (tag_effect b cb.input_not_saved).stack, shared.stack]
  have traces : (frameTrace a ++ observations coordinateCode (tagged a)) ++ observations leaveCode (checked a) =
      (frameTrace b ++ observations coordinateCode (tagged b)) ++ observations leaveCode (checked b) := by
    rw [public_frame shared, public_coordinate shared ca cb, public_exit (checked_pc_public shared ca cb ka kb) sp]
  exact ⟨_, _, _, la, traces ▸ lb, rejected_result ca ea (bad_range_answer badA),
    rejected_result cb eb (bad_range_answer badB), coordinate_exit_bound a⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 10000000 in
private theorem square_pair {a b : CPU} (shared : SamePublic a b)
    (ca : EntryResources a) (cb : EntryResources b) (ka : Constants a) (kb : Constants b)
    (tagA : recognizedTag (tagInput a)) (rangeA : (coordinateInput a).value < prime) : SerialPair a b := by
  have tagB : recognizedTag (tagInput b) := shared.tag ▸ tagA
  have rangeB : (coordinateInput b).value < prime := shared.coordinate ▸ rangeA
  let ra := compute_radicand ca ka tagA rangeA
  let rb := compute_radicand cb kb tagB rangeB
  obtain ⟨sa, xa⟩ := compute_candidate ra ca ka
  obtain ⟨sb, xb⟩ := compute_candidate rb cb kb
  have ga := check_candidate xa ca ka
  have gb := check_candidate xb cb kb
  have square := public_square shared xa xb ga gb (public_candidate shared ca cb ka kb ra rb)
  have pc := public_valid_pc shared ga gb
  by_cases good : validRoot a
  · have valid := shared.root.mp good
    have ya := select_parity ga good ca ka
    have yb := select_parity gb valid cb kb
    obtain ⟨ua, ta, readyA, signA⟩ := select_sign ya ca ka
    obtain ⟨ub, tb, readyB, signB⟩ := select_sign yb cb kb
    have parity := public_parity shared ya yb (wa := ga.state) (wb := gb.state) pc square
    have signed := public_sign shared ya yb parity signA signB
    have stores := WriteSite.result.public_trace (readyA.state.public_addresses shared readyB.state
      (by rw [readyA.pc, readyB.pc, shared.pc]))
    let pa := publish readyA ca ka
    let pb := publish readyB cb kb
    have ending := public_exit (pa.pc.trans (by rw [pb.pc, shared.pc]))
      (pa.state.stack.trans (by rw [pb.state.stack, shared.stack]))
    have traces : (ta ++ observations WriteSite.result.code ua) ++ observations leaveCode (published ua) =
        (tb ++ observations WriteSite.result.code ub) ++ observations leaveCode (published ub) := by
      rw [signed, stores, ending]
    obtain ⟨first, retA⟩ := pa.state.exit ca pa.pc
    obtain ⟨second, retB⟩ := pb.state.exit cb pb.pc
    have small : ta.length ≤ powerSteps + 2586 := by
      have cost := sign_bound signA.shape
      have pCost := parity_bound (squareTrace (ra.power_resources ca ka) sa) (passedGate sa)
      have sCost := square_bound (ra.power_resources ca ka) sa
      omega
    exact ⟨_, _, _, first, traces ▸ second,
      serial_success_result retA pa.state pa.status _ pa.result (serial_answer (encoded_answer tagA rangeA) good) ⟨tagA, rangeA⟩,
      serial_success_result retB pb.state pb.status _ pb.result (serial_answer (encoded_answer tagB rangeB) valid) ⟨tagB, rangeB⟩,
      publish_exit_bound ua small⟩
  · have invalid : ¬ validRoot b := fun h => good (shared.root.mpr h)
    obtain ⟨ta, first, resultA, bound⟩ := serial_nonsquare ga ca (encoded_answer tagA rangeA) good
    obtain ⟨tb, second, resultB, _⟩ := serial_nonsquare gb cb (encoded_answer tagB rangeB) invalid
    have ending := public_exit pc (ga.state.stack.trans (by rw [gb.state.stack, shared.stack]))
    have traces : squareTrace (ra.power_resources ca ka) sa ++ observations leaveCode (passedGate sa) =
        squareTrace (rb.power_resources cb kb) sb ++ observations leaveCode (passedGate sb) := by
      rw [square, ending]
    exact ⟨_, ta, tb, first, traces ▸ second, resultA, resultB, bound⟩

theorem serial_public {a b : CPU} (shared : SamePublic a b)
    (ca : EntryResources a) (cb : EntryResources b) (ka : Constants a) (kb : Constants b) : SerialPair a b := by
  by_cases tag : recognizedTag (tagInput a)
  · by_cases range : (coordinateInput a).value < prime
    · exact square_pair shared ca cb ka kb tag range
    · exact range_pair shared ca cb ka kb tag range
  · exact tag_pair shared ca cb tag

end Discv5.Imported.Secp256k1LiftX.RISCV64
