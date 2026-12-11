import Proofs.Discv5ShellReceiveARM64LinuxPublicClock
import Proofs.Discv5ShellReceiveARM64LinuxAmbient

namespace Discv5.ShellReceive.ARM64.Linux

open Arm64 Discv5.Baseline

theorem ordinary_read_loan {owner s ins a n}
    (loan : UserLoan owner s ins)
    (read : (Discv5.ShellSockaddr.ARM64.observe ins s).read = some (a,n)) :
    ReadLoan owner s a n := by
  cases ins <;> simp only [Discv5.ShellSockaddr.ARM64.observe] at read <;> try contradiction
  all_goals obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj read)
  all_goals exact loan

private theorem user_observe_public {h s t} (same : PublicView h s t) (i : Slot) (ins : Instr) :
    observe i ins s = observe i ins t := by
  unfold observe
  rw [public_observation same ins, same.replace]
  rfl

private theorem child_clock_code {owner s : State} (entry : Entry table socket deadline owner)
    (whereAt : s.pc = clockBase owner.pc) :
    Visible (eventStorage owner).Contains s.pc 68 := by
  rw [whereAt]
  simpa only [clockCode, BitVec.add_zero] using
    exec_visible entry (r := clockCode owner) (by simp [executableRegions])
      (off := 0) (n := 68) (by change 0 + 68 ≤ 68; decide)

private theorem child_endpoint_code {owner s : State} (entry : Entry table socket deadline owner)
    (whereAt : s.pc = endpointBase owner.pc) :
    Visible (eventStorage owner).Contains s.pc 136 := by
  rw [whereAt]
  simpa only [endpointCode, BitVec.add_zero] using
    exec_visible entry (r := endpointCode owner) (by simp [executableRegions])
      (off := 0) (n := 136) (by change 0 + 136 ≤ 136; decide)

private theorem child_clock_buffer {owner s : State} (entry : Entry table socket deadline owner)
    (stack : s.sp = owner.sp - 224) :
    Visible (eventStorage owner).Contains (Discv5.ShellNow.ARM64.Linux.buffer s) 16 := by
  have base : Discv5.ShellNow.ARM64.Linux.buffer s = (frame owner).base := by
    unfold Discv5.ShellNow.ARM64.Linux.buffer frame
    rw [stack]
    simp only [BitVec.sub_eq_add_neg, BitVec.add_assoc]
    rfl
  rw [base]
  intro j bounded hidden
  apply entry.outputApart _ _ hidden
  have span := offset_span (entry.regions (frame owner) (by simp [readableRegions]))
    (off := 0) (width := 16) (by change 0 + 16 ≤ 240; decide) j bounded
  simpa only [BitVec.add_zero] using span

theorem Replay.public {owner owner' s t u v : State} {trace other effects actual}
    (entry : Entry table socket deadline owner)
    (ownerSame : PublicView (eventStorage owner).Contains owner owner')
    (left : Replay owner s trace effects t) (right : Replay owner' u other actual v)
    (effectsSame : PublicEffects effects actual)
    (same : PublicView (eventStorage owner).Contains s u)
    (returnedLeft : t.pc = continuation owner) (returnedRight : v.pc = continuation owner') :
    trace = other ∧ PublicView (eventStorage owner).Contains t v := by
  have bases := ownerSame.pc
  induction left generalizing u v other actual with
  | done =>
    obtain ⟨rfl, rfl, _⟩ := right.returned_only (same.pc.symm.trans (returnedLeft.trans ownerSame.link))
    exact ⟨rfl, same⟩
  | ordinary i instr fetched live normal loan step tail ih =>
    cases right with
    | done => exact (live (same.pc.trans (returnedRight.trans ownerSame.link.symm))).elim
    | ordinary j instr' fetched' live' normal' loan' step' tail' =>
      have idx := pc_unique owner.pc (fetched.2.1.symm.trans (same.pc.trans (by
        simpa only [← bases] using fetched'.2.1)))
      subst j
      have insEq := Option.some.inj (fetched.2.2.1.symm.trans fetched'.2.2.1)
      subst instr'
      have next := supported_public (userProgram owner.pc) _ _ instr same
        (kind_for fetched.2.2.1 normal) (fun a n read => read_visible entry (ordinary_read_loan loan read))
      rw [step] at next
      rw [bases, step'] at next
      obtain ⟨obs, after⟩ := ih tail' effectsSame next returnedLeft returnedRight
      exact ⟨by rw [user_observe_public same i instr, obs], after⟩
    | clock c' atPC' live' link' stack' checked' child' tail' =>
      have pcEq := fetched.2.1.symm.trans (same.pc.trans (by simpa only [← bases] using atPC'))
      exact (slot_not_clock pcEq).elim
    | endpoint atPC' live' link' stack' checked' source' target' child' tail' =>
      have pcEq := fetched.2.1.symm.trans (same.pc.trans (by simpa only [← bases] using atPC'))
      exact (slot_not_endpoint pcEq).elim
    | poll c' fetched' live' number' loan' tail' =>
      have pcEq := fetched.2.1.symm.trans (same.pc.trans (by simpa only [← bases] using fetched'.2.1))
      have idx := pc_unique owner.pc pcEq
      subst i
      exact (normal (Option.some.inj (fetched.2.2.1.symm.trans fetched'.2.2.1))).elim
    | receive c' fetched' live' number' loan' tail' =>
      have pcEq := fetched.2.1.symm.trans (same.pc.trans (by simpa only [← bases] using fetched'.2.1))
      have idx := pc_unique owner.pc pcEq
      subst i
      exact (normal (Option.some.inj (fetched.2.2.1.symm.trans fetched'.2.2.1))).elim
  | clock c atPC live link stack checked child tail ih =>
    cases right with
    | done => exact (live (same.pc.trans (returnedRight.trans ownerSame.link.symm))).elim
    | ordinary j instr' fetched' live' normal' loan' step' tail' =>
      have pcEq := atPC.symm.trans (same.pc.trans (by simpa only [← bases] using fetched'.2.1))
      exact (slot_not_clock pcEq.symm).elim
    | clock c' atPC' live' link' stack' checked' child' tail' =>
      cases effectsSame with
      | clock _ matched =>
        obtain ⟨obs, next⟩ := clock_public checked child child'
          (child_clock_code entry atPC) (child_clock_buffer entry stack) same
        obtain ⟨rest, after⟩ := ih tail' matched next returnedLeft returnedRight
        exact ⟨by rw [obs, rest], after⟩
    | endpoint atPC' live' link' stack' checked' source' target' child' tail' =>
      have pcEq := atPC.symm.trans (same.pc.trans (by simpa only [← bases] using atPC'))
      exact (clock_not_endpoint pcEq).elim
    | poll c' fetched' live' number' loan' tail' =>
      have pcEq := atPC.symm.trans (same.pc.trans (by simpa only [← bases] using fetched'.2.1))
      exact (slot_not_clock pcEq.symm).elim
    | receive c' fetched' live' number' loan' tail' =>
      have pcEq := atPC.symm.trans (same.pc.trans (by simpa only [← bases] using fetched'.2.1))
      exact (slot_not_clock pcEq.symm).elim
  | endpoint atPC live link stack checked source target child tail ih =>
    cases right with
    | done => exact (live (same.pc.trans (returnedRight.trans ownerSame.link.symm))).elim
    | ordinary j instr' fetched' live' normal' loan' step' tail' =>
      have pcEq := atPC.symm.trans (same.pc.trans (by simpa only [← bases] using fetched'.2.1))
      exact (slot_not_endpoint pcEq.symm).elim
    | clock c' atPC' live' link' stack' checked' child' tail' =>
      have pcEq := atPC.symm.trans (same.pc.trans (by simpa only [← bases] using atPC'))
      exact (clock_not_endpoint pcEq.symm).elim
    | endpoint atPC' live' link' stack' checked' source' target' child' tail' =>
      rw [← atPC, ← link] at child
      rw [← atPC', ← link'] at child'
      obtain ⟨obs, next⟩ := endpoint_public checked child child'
        (child_endpoint_code entry atPC) (read_visible entry source) same
      obtain ⟨rest, after⟩ := ih tail' effectsSame next returnedLeft returnedRight
      exact ⟨by rw [obs, rest], after⟩
    | poll c' fetched' live' number' loan' tail' =>
      have pcEq := atPC.symm.trans (same.pc.trans (by simpa only [← bases] using fetched'.2.1))
      exact (slot_not_endpoint pcEq.symm).elim
    | receive c' fetched' live' number' loan' tail' =>
      have pcEq := atPC.symm.trans (same.pc.trans (by simpa only [← bases] using fetched'.2.1))
      exact (slot_not_endpoint pcEq.symm).elim
  | poll c fetched live number loan tail ih =>
    cases right with
    | done => exact (live (same.pc.trans (returnedRight.trans ownerSame.link.symm))).elim
    | ordinary j instr' fetched' live' normal' loan' step' tail' =>
      have pcEq := fetched.2.1.symm.trans (same.pc.trans (by simpa only [← bases] using fetched'.2.1))
      have idx := pc_unique owner.pc pcEq
      subst j
      exact (normal' (Option.some.inj (fetched'.2.2.1.symm.trans fetched.2.2.1))).elim
    | clock c' atPC' live' link' stack' checked' child' tail' =>
      have pcEq := fetched.2.1.symm.trans (same.pc.trans (by simpa only [← bases] using atPC'))
      exact (slot_not_clock pcEq).elim
    | endpoint atPC' live' link' stack' checked' source' target' child' tail' =>
      have pcEq := fetched.2.1.symm.trans (same.pc.trans (by simpa only [← bases] using atPC'))
      exact (slot_not_endpoint pcEq).elim
    | poll c' fetched' live' number' loan' tail' =>
      cases effectsSame with
      | poll _ matched =>
        obtain ⟨obs, after⟩ := ih tail' matched (poll_public_return same _) returnedLeft returnedRight
        exact ⟨by rw [same.pc, poll_public_call entry loan same, obs], after⟩
    | receive c' fetched' live' number' loan' tail' =>
      have pcEq := fetched.2.1.symm.trans (same.pc.trans (by simpa only [← bases] using fetched'.2.1))
      have idx := pc_unique owner.pc pcEq
      exact ((by decide : pollSlot ≠ receiveSlot) idx).elim
  | receive c fetched live number loan tail ih =>
    cases right with
    | done => exact (live (same.pc.trans (returnedRight.trans ownerSame.link.symm))).elim
    | ordinary j instr' fetched' live' normal' loan' step' tail' =>
      have pcEq := fetched.2.1.symm.trans (same.pc.trans (by simpa only [← bases] using fetched'.2.1))
      have idx := pc_unique owner.pc pcEq
      subst j
      exact (normal' (Option.some.inj (fetched'.2.2.1.symm.trans fetched.2.2.1))).elim
    | clock c' atPC' live' link' stack' checked' child' tail' =>
      have pcEq := fetched.2.1.symm.trans (same.pc.trans (by simpa only [← bases] using atPC'))
      exact (slot_not_clock pcEq).elim
    | endpoint atPC' live' link' stack' checked' source' target' child' tail' =>
      have pcEq := fetched.2.1.symm.trans (same.pc.trans (by simpa only [← bases] using atPC'))
      exact (slot_not_endpoint pcEq).elim
    | poll c' fetched' live' number' loan' tail' =>
      have pcEq := fetched.2.1.symm.trans (same.pc.trans (by simpa only [← bases] using fetched'.2.1))
      have idx := pc_unique owner.pc pcEq
      exact ((by decide : receiveSlot ≠ pollSlot) idx).elim
    | receive c' fetched' live' number' loan' tail' =>
      cases effectsSame with
      | receive reply matched =>
        obtain ⟨obs, after⟩ := ih tail' matched (receive_public_return entry loan same reply) returnedLeft returnedRight
        exact ⟨by rw [same.pc, receive_public_call entry loan same, obs], after⟩

end Discv5.ShellReceive.ARM64.Linux
