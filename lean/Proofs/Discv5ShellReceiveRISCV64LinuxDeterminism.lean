import Proofs.Discv5ShellReceiveRISCV64LinuxDeliver

namespace Discv5.ShellReceive.RISCV64.Linux

open LeanRV64D Discv5.Baseline Discv5.RISCV64.LinuxRAM
open Discv5.LoadBE.RISCV64 (Machine Site)
open Discv5.ShellNow.LinuxRISCV64 (pc sp link)

set_option maxRecDepth 15000
set_option maxHeartbeats 3000000

theorem pcAtActual {owner s : Machine} {i : Site} (actual : currentAt owner s i) :
    pc s = pc owner + BitVec.ofNat 64 i.offset := by
  simp [pc, actual.2.1]

private theorem separated {sites : List Site}
    (different : sites.Pairwise (fun i j => i.offset ≠ j.offset)) {i j : Site}
    (li : i ∈ sites) (lj : j ∈ sites) (offset : i.offset = j.offset) : i = j := by
  induction sites with
  | nil => simp at li
  | cons first rest ih =>
    obtain ⟨neq, tail⟩ := List.pairwise_cons.mp different
    rcases List.mem_cons.mp li with rfl | left <;> rcases List.mem_cons.mp lj with rfl | right
    · rfl
    · exact (neq _ right offset).elim
    · exact (neq _ left offset.symm).elim
    · exact ih tail left right

private theorem actualDistinct : sites.Pairwise (fun i j => i.offset ≠ j.offset) := by decide +kernel

theorem sameSite {owner s : Machine} {i j : Site}
    (first : currentAt owner s i) (second : currentAt owner s j) : i = j := by
  have eq := (BitVec.add_right_inj (pc owner)).mp ((pcAtActual first).symm.trans (pcAtActual second))
  have bound : ∀ i ∈ sites, Site.offset i < 2^64 := by decide +kernel
  have nat := congrArg BitVec.toNat eq
  rw [BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (bound _ first.1),
    Nat.mod_eq_of_lt (bound _ second.1)] at nat
  exact separated actualDistinct first.1 second.1 nat

theorem actualNotClock {owner s : Machine} {i : Site} (actual : currentAt owner s i) :
    pc s ≠ clockBase (pc owner) := by
  have different : ∀ i ∈ sites, BitVec.ofNat 64 (Site.offset i) ≠ -576#64 := by decide +kernel
  intro same
  have same' := (pcAtActual actual).symm.trans same
  change pc owner + BitVec.ofNat 64 i.offset = pc owner - 576#64 at same'
  rw [BitVec.sub_eq_add_neg] at same'
  exact different i actual.1 ((BitVec.add_right_inj _).mp same')

theorem actualNotEndpoint {owner s : Machine} {i : Site} (actual : currentAt owner s i) :
    pc s ≠ endpointBase (pc owner) := by
  have different : ∀ i ∈ sites, BitVec.ofNat 64 (Site.offset i) ≠ -720#64 := by decide +kernel
  intro same
  have same' := (pcAtActual actual).symm.trans same
  change pc owner + BitVec.ofNat 64 i.offset = pc owner - 720#64 at same'
  rw [BitVec.sub_eq_add_neg] at same'
  exact different i actual.1 ((BitVec.add_right_inj _).mp same')

theorem clockNotEndpoint (base : Address) : clockBase base ≠ endpointBase base := by
  intro eq
  change base - 576#64 = base - 720#64 at eq
  rw [BitVec.sub_eq_add_neg, BitVec.sub_eq_add_neg] at eq
  exact (by decide : -(576#64) ≠ -(720#64)) ((BitVec.add_right_inj _).mp eq)

theorem ordinaryNotTrap {owner s : Machine} {i j : Site} (actual : currentAt owner s i)
    (ordinary : i.instr ≠ .ECALL ()) (other : currentAt owner s j) (trap : j.instr = .ECALL ()) : False := by
  cases sameSite actual other
  exact ordinary trap

theorem pollNotReceive {owner s : Machine} {i j : Site} (actual : currentAt owner s i)
    (poll : i.offset = pollOffset) (other : currentAt owner s j) (receive : j.offset = receiveOffset) : False := by
  cases sameSite actual other
  exact (by decide : pollOffset ≠ receiveOffset) (poll.symm.trans receive)

def Finished (place : Placement) (s t : Machine) (trace : List Observation) (effects : List Effect) : Prop :=
  Replay place s s trace effects t ∧ t.regs.get? .PC = some (link s)

theorem Replay.extend {place : Placement} {owner s t u : Machine}
    {trace other : List Observation} {effects actual : List Effect} {rest : List NativeInput}
    (left : Replay place owner s trace effects t) (right : Replay place owner s other actual u)
    (receipts : actual.map Effect.input = effects.map Effect.input ++ rest)
    (returned : u.regs.get? .PC = some (link owner)) :
    ∃ suffix remaining, other = trace ++ suffix ∧ actual = effects ++ remaining ∧
      remaining.map Effect.input = rest ∧ Replay place owner t suffix remaining u := by
  induction left generalizing u other actual with
  | done =>
    exact ⟨other, actual, rfl, rfl, receipts, right⟩
  | ordinary i atI ordinary loan step tail ih =>
    cases right with
    | done => exact (atI.2.2.1 (by simp [pc, returned])).elim
    | ordinary j atJ _ _ step' tail' =>
      cases sameSite atI atJ
      rw [step] at step'
      cases step'
      obtain ⟨suffix, remaining, traceEq, tailEq, receiptEq, replay⟩ := ih tail' receipts returned
      exact ⟨suffix, remaining, by rw [traceEq]; rfl, tailEq, receiptEq, replay⟩
    | clock _ _ _ atPC => exact (actualNotClock atI atPC).elim
    | endpoint _ _ atPC => exact (actualNotEndpoint atI atPC).elim
    | poll _ atJ _ trap => exact (ordinaryNotTrap atI ordinary atJ trap).elim
    | receive _ atJ _ trap => exact (ordinaryNotTrap atI ordinary atJ trap).elim
  | clock c childPlace linked atPC live returnPC stack checked child tail ih =>
    cases right with
    | done => exact (live (by simp [pc, returned])).elim
    | ordinary _ atI => exact (actualNotClock atI atPC).elim
    | endpoint _ _ atEndpoint => exact (clockNotEndpoint _ (atPC.symm.trans atEndpoint)).elim
    | poll _ atI => exact (actualNotClock atI atPC).elim
    | receive _ atI => exact (actualNotClock atI atPC).elim
    | clock c' childPlace' linked' _ _ _ _ _ child' tail' =>
      simp only [List.map_cons, List.cons_append, List.cons.injEq, Effect.input] at receipts
      obtain ⟨head, receipts⟩ := receipts
      cases NativeInput.clock.inj head
      cases linked
      cases linked'
      obtain ⟨stateEq, traceEq⟩ := child.1.unique child'.1 child.2 child'.2
      cases stateEq
      cases traceEq
      obtain ⟨suffix, remaining, traceEq, tailEq, receiptEq, replay⟩ := ih tail' receipts returned
      exact ⟨suffix, remaining, by rw [traceEq, List.append_assoc], by rw [tailEq]; rfl, receiptEq, replay⟩
  | endpoint childPlace linked atPC live returnPC checked source target child tail ih =>
    cases right with
    | done => exact (live (by simp [pc, returned])).elim
    | ordinary _ atI => exact (actualNotEndpoint atI atPC).elim
    | clock _ _ _ atClock => exact (clockNotEndpoint _ (atClock.symm.trans atPC)).elim
    | poll _ atI => exact (actualNotEndpoint atI atPC).elim
    | receive _ atI => exact (actualNotEndpoint atI atPC).elim
    | endpoint _ _ _ _ _ _ _ _ child' tail' =>
      obtain ⟨stateEq, traceEq⟩ := child.1.unique child'.1 child.2 child'.2
      cases stateEq
      cases traceEq
      obtain ⟨suffix, remaining, traceEq, tailEq, receiptEq, replay⟩ := ih tail' receipts returned
      exact ⟨suffix, remaining, by rw [traceEq, List.append_assoc], tailEq, receiptEq, replay⟩
  | poll i atI offset trap grant number prepared c tail ih =>
    cases right with
    | done => exact (atI.2.2.1 (by simp [pc, returned])).elim
    | ordinary _ atJ ordinary => exact (ordinaryNotTrap atJ ordinary atI trap).elim
    | clock _ _ _ atPC => exact (actualNotClock atI atPC).elim
    | endpoint _ _ atPC => exact (actualNotEndpoint atI atPC).elim
    | receive _ atJ offset' => exact (pollNotReceive atI offset atJ offset').elim
    | poll j atJ _ _ _ _ prepared' c' tail' =>
      cases sameSite atI atJ
      rw [prepared] at prepared'
      cases prepared'
      simp only [List.map_cons, List.cons_append, List.cons.injEq, Effect.input] at receipts
      obtain ⟨head, receipts⟩ := receipts
      cases NativeInput.poll.inj head
      obtain ⟨suffix, remaining, traceEq, tailEq, receiptEq, replay⟩ := ih tail' receipts returned
      exact ⟨suffix, remaining, by rw [traceEq]; rfl, by rw [tailEq]; rfl, receiptEq, replay⟩
  | receive i atI offset trap grant number flags prepared c tail ih =>
    cases right with
    | done => exact (atI.2.2.1 (by simp [pc, returned])).elim
    | ordinary _ atJ ordinary => exact (ordinaryNotTrap atJ ordinary atI trap).elim
    | clock _ _ _ atPC => exact (actualNotClock atI atPC).elim
    | endpoint _ _ atPC => exact (actualNotEndpoint atI atPC).elim
    | poll _ atJ offset' => exact (pollNotReceive atJ offset' atI offset).elim
    | receive j atJ _ _ _ _ _ prepared' c' tail' =>
      cases sameSite atI atJ
      rw [prepared] at prepared'
      cases prepared'
      simp only [List.map_cons, List.cons_append, List.cons.injEq, Effect.input] at receipts
      obtain ⟨head, receipts⟩ := receipts
      cases NativeInput.receive.inj head
      obtain ⟨suffix, remaining, traceEq, tailEq, receiptEq, replay⟩ := ih tail' receipts returned
      exact ⟨suffix, remaining, by rw [traceEq]; rfl, by rw [tailEq]; rfl, receiptEq, replay⟩

theorem Replay.returnedOnly {place : Placement} {owner s t : Machine} {trace : List Observation} {effects : List Effect}
    (run : Replay place owner s trace effects t) (returned : s.regs.get? .PC = some (link owner)) :
    t = s ∧ trace = [] ∧ effects = [] := by
  have pcEq : pc s = link owner := by simp [pc, returned]
  cases run with
  | done => exact ⟨rfl, rfl, rfl⟩
  | ordinary _ actual => exact (actual.2.2.1 pcEq).elim
  | clock _ _ _ _ live => exact (live pcEq).elim
  | endpoint _ _ _ live => exact (live pcEq).elim
  | poll _ actual => exact (actual.2.2.1 pcEq).elim
  | receive _ actual => exact (actual.2.2.1 pcEq).elim

theorem Finished.unique {place : Placement} {s t u : Machine}
    {trace other : List Observation} {effects actual : List Effect}
    (first : Finished place s t trace effects) (second : Finished place s u other actual)
    (inputs : actual.map Effect.input = effects.map Effect.input) :
    u = t ∧ other = trace ∧ actual = effects := by
  obtain ⟨suffix, remaining, eq, effectsEq, _, more⟩ := first.1.extend second.1
    (rest := []) (by simpa only [List.append_nil] using inputs) second.2
  obtain ⟨same, rfl, rfl⟩ := more.returnedOnly first.2
  exact ⟨same, eq.trans (List.append_nil _), effectsEq.trans (List.append_nil _)⟩

end Discv5.ShellReceive.RISCV64.Linux
