import Proofs.Discv5SessionPutARM64EntryPolicyContract
import Proofs.Discv5SessionPutARM64Unique
namespace Discv5.SessionPut.ARM64
open Arm64 Discv5.Baseline Discv5.SessionFind.ARM64
set_option maxRecDepth 16384
set_option maxHeartbeats 1000000

theorem entry_policy_equal {base stop : Address} {a b : State}
    (ha : EntryPolicy base stop a) (hb : EntryPolicy base stop b)
    (pub : EntryPublicEq base a b) :
    ∃ full za zb, Replay base stop a full za ∧ Replay base stop b full zb ∧
      EntryFacts base stop a za full ∧ EntryFacts base stop b zb full ∧
      za.pc = stop ∧ zb.pc = stop ∧ za.readReg64 .x0 = zb.readReg64 .x0 ∧
      (∀ ua ub xs ys, Replay base stop a xs ua → Replay base stop b ys ub → xs.length = ys.length → xs = ys) ∧
      (∀ ua xs, Replay base stop a xs ua → xs.length < full.length → ∃ i, ua.status = .Running ∧ ua.pc ≠ stop ∧ (program base).fetchMem ua.mem ua.pc = some i) ∧
      (∀ ub ys, Replay base stop b ys ub → ys.length < full.length → ∃ i, ub.status = .Running ∧ ub.pc ≠ stop ∧ (program base).fetchMem ub.mem ub.pc = some i) ∧
      (∀ ua xs, Replay base stop a xs ua → xs.length ≤ full.length) ∧
      (∀ ub ys, Replay base stop b ys ub → ys.length ≤ full.length) := by
  have firstA : Discv5.Copy.ARM64.Entry (firstCopyProxy base a) := copy_proxy_of_access _ _ _ _ _ _ ha.firstAccess
  have firstB : Discv5.Copy.ARM64.Entry (firstCopyProxy base b) := copy_proxy_of_access _ _ _ _ _ _ hb.firstAccess
  have secondA : Discv5.Copy.ARM64.Entry (secondCopyProxy base a) := copy_proxy_of_access _ _ _ _ _ _ ha.secondAccess
  have secondB : Discv5.Copy.ARM64.Entry (secondCopyProxy base b) := copy_proxy_of_access _ _ _ _ _ _ hb.secondAccess
  have writeA : WriteReady base stop (writeEntryProxy a (selectedAtEntry a)) := write_proxy_of_access _ _ ha.writeAccess
  have writeB : WriteReady base stop (writeEntryProxy b (selectedAtEntry b)) := write_proxy_of_access _ _ hb.writeAccess
  obtain ⟨full,za,zb,runA,runB,stopA,stopB,eq,other⟩ :=
    entry_public_all_prefixes_policy ha.loaded hb.loaded ha.running hb.running ha.pc hb.pc
      (fun i hi => ha.stops i (by omega)) ha.lower hb.lower ha.aligned hb.aligned ha.separate hb.separate
      ha.writable hb.writable ha.publicOutside hb.publicOutside ha.findEntry hb.findEntry ha.findSafety hb.findSafety
      ha.findStopOriginal hb.findStopOriginal (ha.stops 15 (by decide)) (fun i lo hi => ha.stops i (by omega))
      firstA firstB ha.firstFramePolicy hb.firstFramePolicy pub (ha.stops 38 (by decide)) ha.copyStop
      ha.putApartOriginal hb.putApartOriginal (fun i lo hi => ha.stops i (by omega)) secondA secondB
      ha.secondFramePolicy hb.secondFramePolicy ha.stop42 ha.copyStop2 writeA writeB ha.writeSafety hb.writeSafety
      ha.abiSafety hb.abiSafety ha.returnStop hb.returnStop
  obtain ⟨fa,xa,frA,factsA⟩ := entry_policy_execution ha
  obtain ⟨fb,xb,frB,factsB⟩ := entry_policy_execution hb
  have faStop : fa.pc = stop := factsA.1.trans ha.returnStop
  have fbStop : fb.pc = stop := factsB.1.trans hb.returnStop
  obtain ⟨eqA,trA⟩ := replay_completed_unique runA stopA frA faStop
  obtain ⟨eqB,trB⟩ := replay_completed_unique runB stopB frB fbStop
  have effectsA : EntryFacts base stop a za full := by rw [eqA,trA]; exact factsA
  have effectsB : EntryFacts base stop b zb full := by rw [eqB,trB]; exact factsB
  exact ⟨full,za,zb,runA,runB,effectsA,effectsB,stopA,stopB,eq,other⟩
end Discv5.SessionPut.ARM64
