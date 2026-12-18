import Proofs.Discv5ShellOpenRISCV64LinuxPublish

namespace Discv5.ShellOpen.RISCV64.Linux

open Discv5.ShellOpen.Linux
open Discv5.ShellSockaddr (UDPEndpoint)
open Discv5.ShellReceive.RISCV64.Linux (Placement memoryView inRegions readGPR accesses operands
  RAM complete storePartial endpointPlacement EndpointObservation executeScalar prepare retire GPR Registers update agrees)
open Discv5.ShellReceive.RISCV64.Linux (Local StoreWidth ordinaryInstruction ArithmeticReady
  agreesNext agreesPC agreesWrite)

open LeanRV64D LeanRV64D.Functions
open Discv5.Baseline Discv5.RISCV64.LinuxRAM Discv5.RISCV64.LinkedFetch
open Discv5.LoadBE.RISCV64 (Machine Site granulesAt)
open Discv5.ShellNow.LinuxRISCV64 (pc sp link)
open Discv5.ENREndpoint.RISCV64 (writeRAM)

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

theorem actualNotSockaddr {owner s : Machine} {i : Site} (actual : currentAt owner s i) :
    pc s ≠ sockaddrBase (pc owner) := by
  have different : ∀ i ∈ sites, BitVec.ofNat 64 (Site.offset i) ≠ -432#64 := by decide +kernel
  intro same
  have same' := (pcAtActual actual).symm.trans same
  change pc owner + BitVec.ofNat 64 i.offset = pc owner - 432#64 at same'
  rw [BitVec.sub_eq_add_neg] at same'
  exact different i actual.1 ((BitVec.add_right_inj _).mp same')

theorem actualNotEndpoint {owner s : Machine} {i : Site} (actual : currentAt owner s i) :
    pc s ≠ endpointBase (pc owner) := by
  have different : ∀ i ∈ sites, BitVec.ofNat 64 (Site.offset i) ≠ -288#64 := by decide +kernel
  intro same
  have same' := (pcAtActual actual).symm.trans same
  change pc owner + BitVec.ofNat 64 i.offset = pc owner - 288#64 at same'
  rw [BitVec.sub_eq_add_neg] at same'
  exact different i actual.1 ((BitVec.add_right_inj _).mp same')

theorem sockaddrNotEndpoint (base : Address) : sockaddrBase base ≠ endpointBase base := by
  intro eq
  change base - 432#64 = base - 288#64 at eq
  rw [BitVec.sub_eq_add_neg, BitVec.sub_eq_add_neg] at eq
  exact (by decide : -(432#64) ≠ -(288#64)) ((BitVec.add_right_inj _).mp eq)

theorem ordinaryNotTrap {owner s : Machine} {i j : Site} (actual : currentAt owner s i)
    (ordinary : i.instr ≠ .ECALL ()) (other : currentAt owner s j) (trap : j.instr = .ECALL ()) : False := by
  cases sameSite actual other
  exact ordinary trap

theorem trapInjective {a b : Operation} (same : trapOffset a = trapOffset b) : a = b := by
  cases a <;> cases b <;> first | rfl | contradiction

variable {c : Exchange}

theorem Replay.extend {place : Placement} {owner s t u : Machine}
    {trace other : List Observation} {effects actual : List Receipt}
    (left : Replay place c owner s trace effects t) (right : Replay place c owner s other actual u)
    (returned : u.regs.get? .PC = some (link owner)) :
    ∃ suffix remaining, other = trace ++ suffix ∧ actual = effects ++ remaining ∧
      Replay place c owner t suffix remaining u := by
  induction left generalizing u other actual with
  | done =>
    exact ⟨other, actual, rfl, rfl, right⟩
  | ordinary i atI ordinary loan step tail ih =>
    cases right with
    | done => exact (atI.2.2.1 (by simp [pc, returned])).elim
    | ordinary j atJ _ _ step' tail' =>
      cases sameSite atI atJ
      rw [step] at step'
      cases step'
      obtain ⟨suffix, remaining, traceEq, tailEq, replay⟩ := ih tail' returned
      exact ⟨suffix, remaining, by rw [traceEq]; rfl, tailEq, replay⟩
    | sockaddr _ _ atPC => exact (actualNotSockaddr atI atPC).elim
    | endpoint _ _ atPC => exact (actualNotEndpoint atI atPC).elim
    | trap _ atJ _ _ trap => exact (ordinaryNotTrap atI ordinary atJ trap).elim
  | sockaddr childPlace linked atPC live returnPC checked source target child tail ih =>
    cases right with
    | done => exact (live (by simp [pc, returned])).elim
    | ordinary _ atI => exact (actualNotSockaddr atI atPC).elim
    | endpoint _ _ otherPC => exact (sockaddrNotEndpoint _ (atPC.symm.trans otherPC)).elim
    | trap _ atI => exact (actualNotSockaddr atI atPC).elim
    | sockaddr _ _ _ _ _ _ _ _ child' tail' =>
      obtain ⟨stateEq, traceEq⟩ := child.1.unique child'.1 child.2 child'.2
      cases stateEq
      cases traceEq
      obtain ⟨suffix, remaining, traceEq, tailEq, replay⟩ := ih tail' returned
      exact ⟨suffix, remaining, by rw [traceEq, List.append_assoc], tailEq, replay⟩
  | endpoint childPlace linked atPC live returnPC checked source target child tail ih =>
    cases right with
    | done => exact (live (by simp [pc, returned])).elim
    | ordinary _ atI => exact (actualNotEndpoint atI atPC).elim
    | sockaddr _ _ otherPC => exact (sockaddrNotEndpoint _ (otherPC.symm.trans atPC)).elim
    | trap _ atI => exact (actualNotEndpoint atI atPC).elim
    | endpoint _ _ _ _ _ _ _ _ child' tail' =>
      obtain ⟨stateEq, traceEq⟩ := child.1.unique child'.1 child.2 child'.2
      cases stateEq
      cases traceEq
      obtain ⟨suffix, remaining, traceEq, tailEq, replay⟩ := ih tail' returned
      exact ⟨suffix, remaining, by rw [traceEq, List.append_assoc], tailEq, replay⟩
  | trap i atI op site trap grant prepared tail ih =>
    cases right with
    | done => exact (atI.2.2.1 (by simp [pc, returned])).elim
    | ordinary _ atJ ordinary => exact (ordinaryNotTrap atJ ordinary atI trap).elim
    | sockaddr _ _ atPC => exact (actualNotSockaddr atI atPC).elim
    | endpoint _ _ atPC => exact (actualNotEndpoint atI atPC).elim
    | trap j atJ op' site' _ _ prepared' tail' =>
      cases sameSite atI atJ
      cases trapInjective (site.symm.trans site')
      rw [prepared] at prepared'
      cases prepared'
      obtain ⟨suffix, remaining, traceEq, tailEq, replay⟩ := ih tail' returned
      exact ⟨suffix, remaining, by rw [traceEq]; rfl, by rw [tailEq]; rfl, replay⟩

theorem Replay.returnedOnly {place : Placement} {owner s t : Machine} {trace : List Observation} {effects : List Receipt}
    (run : Replay place c owner s trace effects t) (returned : s.regs.get? .PC = some (link owner)) :
    t = s ∧ trace = [] ∧ effects = [] := by
  have pcEq : pc s = link owner := by simp [pc, returned]
  cases run with
  | done => exact ⟨rfl, rfl, rfl⟩
  | ordinary _ actual => exact (actual.2.2.1 pcEq).elim
  | sockaddr _ _ _ live => exact (live pcEq).elim
  | endpoint _ _ _ live => exact (live pcEq).elim
  | trap _ actual => exact (actual.2.2.1 pcEq).elim

theorem Finished.unique {place : Placement} {s t u : Machine}
    {trace other : List Observation} {effects actual : List Receipt}
    (first : Finished place c s t trace effects) (second : Finished place c s u other actual) :
    u = t ∧ other = trace ∧ actual = effects := by
  obtain ⟨suffix, remaining, eq, effectsEq, more⟩ := first.1.extend second.1 second.2
  obtain ⟨same, rfl, rfl⟩ := more.returnedOnly first.2
  exact ⟨same, eq.trans (List.append_nil _), effectsEq.trans (List.append_nil _)⟩

end Discv5.ShellOpen.RISCV64.Linux
