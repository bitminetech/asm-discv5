import Proofs.Discv5SessionPutRISCV64PublicSelection
import Proofs.Discv5SessionPutRISCV64Program

namespace Discv5.SessionPut.RISCV64

set_option maxRecDepth 4096
set_option maxHeartbeats 1700000
set_option linter.unusedSimpArgs false

open LeanRV64D Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM
open Discv5.LogDistance.RISCV64 (Machine link)
open Discv5.Bucket.RISCV64 (Placement view)
open Discv5.SessionFind (slotCount qualifies reference)
open Discv5.SessionFind.RISCV64 (slotData slotAddress request endpointBytes)

private theorem oldest_public {p q : Placement} {s u : Machine} (pub : PublicEq p q s u)
    {i best : Nat} (hi : i < slotCount) (hb : best < slotCount) :
    oldestAfter p s i best = oldestAfter q u i best := by
  unfold oldestAfter
  rw [pub.markers i hi, pub.markers best hb]

private theorem public_eviction {p q : Placement} {s u : Machine} (pub : PublicEq p q s u) (base : Address)
    (n i best : Nat) (bound : i + n ≤ slotCount) (validBest : best < slotCount) :
    evictionTrace p s base n i best = evictionTrace q u base n i best := by
  induction n generalizing i best with
  | zero => rfl
  | succ n ih =>
    have hi : i < slotCount := by omega
    have newBest : oldestAfter q u i best < slotCount := by
      unfold oldestAfter
      split <;> omega
    simp only [evictionTrace, pub.table, pub.markers i hi, pub.markers best validBest,
      oldest_public pub hi validBest, ih (i + 1) _ (by omega) newBest]

open Discv5.SessionFind.RISCV64 (idMatches fieldMatches probeTrace probeFieldTrace peer
  scanTrace spillsTrace spillSlot exitTrace restoreTrace) in
private theorem find_trace_live_public {p q : Placement} {s u : Machine} (base : Address)
    (sp : stackPointer s = stackPointer u)
    (ctx : Discv5.SessionFind.RISCV64.context s = Discv5.SessionFind.RISCV64.context u)
    (need : needle s = needle u) (remote : endpoint s = endpoint u) (slot : table p s = table q u)
    (mark : ∀ i < slotCount, (slotData p s i).marker = (slotData q u i).marker)
    (id : ∀ i < slotCount, (slotData p s i).marker ≠ 0#64 → idMatches p s i = idMatches q u i)
    (found : ∀ j < slotCount, qualifies (request p s) (endpointBytes p s) (slotData p s j) =
      qualifies (request q u) (endpointBytes q u) (slotData q u j)) :
    Discv5.SessionFind.RISCV64.fullTrace p s base = Discv5.SessionFind.RISCV64.fullTrace q u base := by
  change Discv5.SessionFind.RISCV64.table p s = Discv5.SessionFind.RISCV64.table q u at slot
  change Discv5.SessionFind.RISCV64.needle s = Discv5.SessionFind.RISCV64.needle u at need
  change Discv5.SessionFind.RISCV64.endpoint s = Discv5.SessionFind.RISCV64.endpoint u at remote
  have probe (i : Nat) (fits : i < slotCount) : probeTrace p s base i = probeTrace q u base i := by
    have fields (ep : Bool) : probeFieldTrace p s base i ep = probeFieldTrace q u base i ep := by
      unfold probeFieldTrace
      rw [slot]
      cases ep <;> simp only [peer, Bool.true_eq, Bool.false_eq_true, if_true, if_false, need, remote]
    by_cases live : (slotData p s i).marker = 0#64
    · have zero := (mark i fits).symm.trans live
      simp only [probeTrace, slot, live, zero, show (0#64 != 0#64) = false from by decide +kernel, Bool.false_eq_true, if_false]
    · have cmp : fieldMatches p s i false = fieldMatches q u i false := id i fits live
      simp only [probeTrace, slot, mark i fits, cmp, fields false, fields true]
  have scan (i n : Nat) (bound : i + n ≤ slotCount) :
      scanTrace p s base i n = scanTrace q u base i n := by
    induction n generalizing i with
    | zero => rfl
    | succ n ih =>
      have fits : i < slotCount := by omega
      simp only [scanTrace, probe i fits, found i fits, ih (i + 1) (by omega)]
  have spill (i : Nat) : spillSlot s i = spillSlot u i := by
    change stackPointer s - 112#64 + BitVec.ofNat 64 (8 * i) =
      stackPointer u - 112#64 + BitVec.ofNat 64 (8 * i)
    rw [sp]
  have savedEvents (n : Nat) (fit : n ≤ 13) : spillsTrace s base n fit = spillsTrace u base n fit := by
    induction n with
    | zero => rfl
    | succ n ih => simp only [spillsTrace, ih (by omega), spill]
  have first : Discv5.SessionFind.RISCV64.prepareTrace s base =
      Discv5.SessionFind.RISCV64.prepareTrace u base := by
    simp only [Discv5.SessionFind.RISCV64.prepareTrace, savedEvents, ctx]
  have last : exitTrace s base = exitTrace u base := by
    simp only [exitTrace, Discv5.SessionFind.RISCV64.restoreTrace, spill]
  simp only [Discv5.SessionFind.RISCV64.fullTrace, first, scan 0 slotCount (by omega), last]

private theorem child_public {p : Placement} {s : Machine} {base : Address} (entry : Entry p s base)
    (ready : Prepared p s base (preparedArguments p s base)) :
    let child := findEntryState p s base
    stackPointer child = (localStack s).base ∧
    Discv5.SessionFind.RISCV64.context child = Discv5.SessionFind.RISCV64.context s ∧
    needle child = needle s ∧ endpoint child = endpoint s ∧ table p child = table p s ∧
    (∀ j < slotCount, (slotData p child j).marker = (slotData p s j).marker) ∧
    (∀ j < slotCount, Discv5.SessionFind.RISCV64.idMatches p child j =
      Discv5.SessionFind.RISCV64.idMatches p s j) ∧
    (∀ j < slotCount, qualifies (request p child) (endpointBytes p child) (slotData p child j) =
      qualifies (request p s) (endpointBytes p s) (slotData p s j)) := by
  dsimp only
  obtain ⟨sr, nr, er, state⟩ := find_inputs entry ready
  obtain ⟨slots, queries⟩ := find_data_agrees entry ready
  have sp : stackPointer (findEntryState p s base) = (localStack s).base := by
    unfold stackPointer Discv5.SessionFind.RISCV64.stackPointer findEntryState linkedCall
    simp (config := {decide := true}) only [prepared, read_put_other, ready.stack, Option.getD_some]
  refine ⟨sp, congrArg (· + 8#64) sr, nr, er, congrArg (· + 0x30db0#64) state,
    fun j hj => (slots j hj).1, ?_, ?_⟩
  · intro j hj
    exact compare_word_eq (slots j hj).2.1 (fun i hi => (queries i hi).1)
  · intro j hj
    obtain ⟨mark, id, ep⟩ := slots j hj
    have mid := compare_word_eq id (fun i hi => (queries i hi).1)
    have last := compare_word_eq ep (fun i hi => (queries i hi).2)
    simp only [qualifies, Discv5.SessionFind.identifierSize, Discv5.SessionFind.endpointSize, mark, mid, last]

private theorem public_child_trace {p q : Placement} {s u : Machine} {base : Address}
    (left : Entry p s base) (right : Entry q u base) (pub : PublicEq p q s u) :
    lookupTrace p s base = lookupTrace q u base := by
  obtain ⟨_, _, _, first⟩ := prepare left
  obtain ⟨_, _, _, second⟩ := prepare right
  obtain ⟨sp, sc, sn, se, st, sm, si, sr⟩ := child_public left first
  obtain ⟨up, uc, un, ue, ut, um, ui, ur⟩ := child_public right second
  refine congrArg (event base 17 :: ·) (find_trace_live_public (findTarget base)
    (sp.trans ((congrArg (· - 112#64) pub.stack).trans up.symm))
    (sc.trans ((congrArg (· + 8#64) pub.scratch).trans uc.symm))
    (sn.trans (pub.needle.trans un.symm)) (se.trans (pub.endpoint.trans ue.symm))
    (st.trans (pub.table.trans ut.symm)) ?_ ?_ ?_)
  · intro j fits
    rw [sm j fits, um j fits, pub.markers j fits]
  · intro j fits live
    rw [sm j fits] at live
    rw [si j fits, ui j fits]
    exact compare_word_eq (pub.identifier j fits live) pub.request
  · intro j fits
    rw [sr j fits, ur j fits, qualifying_eq pub j fits]

theorem public_trace {p q : Placement} {s u : Machine} {base : Address}
    (left : Entry p s base) (right : Entry q u base) (pub : PublicEq p q s u) :
    fullTrace p s base = fullTrace q u base := by
  have spill (i : Nat) : spillAddress s i = spillAddress u i := by
    unfold spillAddress localStack
    rw [pub.stack]
  have allocated (n : Nat) (fit : n ≤ 11) : allocateTrace s base n fit = allocateTrace u base n fit := by
    induction n with
    | zero => rfl
    | succ n ih => simp only [allocateTrace, spillEvent, ih (by omega), spill]
  have restored (n : Nat) (fit : n ≤ 11) : restoreTrace s base n fit = restoreTrace u base n fit := by
    induction n with
    | zero => rfl
    | succ n ih => simp only [restoreTrace, restoreEvent, ih (by omega), spill]
  have prep : prepareTrace s base = prepareTrace u base := by
    simp only [prepareTrace, allocated]
  have chooseSlot : selectTrace p s base = selectTrace q u base := by
    unfold selectTrace
    rw [public_reference pub, public_eviction pub base slotCount 0 0 (by omega) (by decide)]
    unfold scanStartTrace
    rw [pub.scratch]
  have output (n : Nat) : wordOutput p s n = wordOutput q u n := by
    unfold wordOutput
    rw [public_selection pub]
  have writes : payloadTrace p s base = payloadTrace q u base := by
    simp only [payloadTrace, keyTrace, keyBase, markerWriteTrace, output, clock, pub.scratch, pub.writeKey, pub.readKey]
  have oneCopy (ep : Bool) : copyCallTrace p s base ep = copyCallTrace q u base ep := by
    unfold copyCallTrace copyOutput copySource
    rw [public_selection pub, pub.needle, pub.endpoint]
  have ret : returnTrace s base = returnTrace u base := by simp only [returnTrace, popTrace, restored]
  simp only [fullTrace, prep, public_child_trace left right pub, chooseSlot, copiesTrace, oneCopy, writes, ret]

theorem public_prefix {p q : Placement} {s u t v : Machine} {base : Address} {xs ys : List Access}
    (left : Entry p s base) (right : Entry q u base) (pub : PublicEq p q s u)
    (sx : Replay base (link s) s xs t) (uy : Replay base (link u) u ys v) (lengths : xs.length = ys.length) :
    xs = ys := by
  rw [(prefix_observations left sx).1, (prefix_observations right uy).1, public_trace left right pub, lengths]

theorem public_completion {p q : Placement} {s u t v : Machine} {base : Address} {xs ys : List Access}
    (left : Entry p s base) (right : Entry q u base) (pub : PublicEq p q s u)
    (sx : Completed base s t xs) (uy : Completed base u v ys) :
    xs = ys ∧ t.regs.get? .PC = v.regs.get? .PC ∧ t.regs.get? .x10 = v.regs.get? .x10 := by
  exact ⟨(completed_trace left sx).trans ((public_trace left right pub).trans (completed_trace right uy).symm),
    sx.2.trans ((congrArg some pub.link).trans uy.2.symm),
    (functional left sx.1 sx.2).pointer.trans
      ((congrArg some (public_selection pub)).trans (functional right uy.1 uy.2).pointer.symm)⟩

theorem public_timing {p q : Placement} {s u t v : Machine} {base : Address} {xs ys : List Access}
    (left : Entry p s base) (right : Entry q u base) (pub : PublicEq p q s u)
    (sx : Completed base s t xs) (uy : Completed base u v ys) (charge : Access → Nat) :
    (xs.map charge).sum = (ys.map charge).sum :=
  congrArg (fun events => (events.map charge).sum) (public_completion left right pub sx uy).1

end Discv5.SessionPut.RISCV64
