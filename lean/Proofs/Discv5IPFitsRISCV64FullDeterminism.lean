import Proofs.Discv5IPFitsRISCV64Determinism

set_option maxRecDepth 4096
set_option maxHeartbeats 1800000
namespace Discv5.IPFits.RISCV64
open LeanRV64D Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM
open Discv5.LogDistance.RISCV64 (Machine)
open Discv5.Bucket.RISCV64 (Placement)

theorem Replay.prefix {p : Placement} {initial : Machine} {base stop : Address} {s t u : Machine}
    {complete head : List Event} (entry : Entry p initial base)
    (all : Replay base stop s complete t) (returned : t.regs.get? .PC = some stop)
    (someSteps : Replay base stop s head u) :
    ∃ tail, complete = head ++ tail ∧ Replay base stop u tail t := by
  induction all generalizing u head with
  | done =>
    cases someSteps with
    | done => exact ⟨[], rfl, .done _⟩
    | next _ _ pc inside _ _ _ _ => exact (inside (Option.some.inj (pc.symm.trans returned))).elim
    | lan pc inside _ _ _ => exact (inside (Option.some.inj (pc.symm.trans returned))).elim
    | prefixCall pc inside _ _ _ => exact (inside (Option.some.inj (pc.symm.trans returned))).elim
  | next i member atPC running fetched decoded retired rest ih =>
    cases someSteps with
    | done => exact ⟨_, rfl, .next i member atPC running fetched decoded retired rest⟩
    | next j member' atPC' _ _ _ retired' rest' =>
      cases same_site member member' (Option.some.inj (atPC.symm.trans atPC'))
      cases EStateM.Result.ok.inj (retired.symm.trans retired') |>.2
      obtain ⟨tail, traceEq, suffix⟩ := ih returned rest'
      exact ⟨tail, congrArg (List.cons _) traceEq, suffix⟩
    | lan pc _ _ _ _ => exact (caller_ne_lan entry member (Option.some.inj (atPC.symm.trans pc))).elim
    | prefixCall pc _ _ _ _ => exact (caller_ne_prefix entry member (Option.some.inj (atPC.symm.trans pc))).elim
  | lan atPC running call resume rest ih =>
    cases someSteps with
    | done => exact ⟨_, rfl, .lan atPC running call resume rest⟩
    | next j member pc _ _ _ _ _ => exact (caller_ne_lan entry member (Option.some.inj (pc.symm.trans atPC))).elim
    | lan pc running' call' resume' rest' =>
      obtain ⟨sameState, sameTrace⟩ := Discv5.IPLAN.RISCV64.Replay.unique call.1 call'.1 call.2 call'.2
      cases sameState
      cases sameTrace
      obtain ⟨tail, traceEq, suffix⟩ := ih returned rest'
      exact ⟨tail, by rw [traceEq, List.append_assoc], suffix⟩
    | prefixCall pc _ _ _ _ => exact (lan_ne_prefix entry (Option.some.inj (atPC.symm.trans pc))).elim
  | @prefixCall child middle final childTrace childTail atPC running call resume rest ih =>
    cases someSteps with
    | done => exact ⟨_, rfl, .prefixCall atPC running call resume rest⟩
    | next j member pc _ _ _ _ _ => exact (caller_ne_prefix entry member (Option.some.inj (pc.symm.trans atPC))).elim
    | lan pc _ _ _ _ => exact (lan_ne_prefix entry (Option.some.inj (pc.symm.trans atPC))).elim
    | prefixCall pc running' call' resume' rest' =>
      obtain ⟨site, member, returnPC⟩ := resume
      have childPC : Discv5.Model.PrefixEqual.RISCV64.pc child = prefixTarget base := by
        unfold Discv5.Model.PrefixEqual.RISCV64.pc
        rw [atPC]
        rfl
      have link : Discv5.Model.PrefixEqual.RISCV64.link child = base + BitVec.ofNat 64 site.offset :=
        Option.some.inj (call.2.symm.trans returnPC)
      have outside : ∀ childSite ∈ Discv5.Model.PrefixEqual.RISCV64.sites,
          Discv5.Model.PrefixEqual.RISCV64.link child ≠ Discv5.Model.PrefixEqual.RISCV64.pc child + BitVec.ofNat 64 childSite.offset := by
        rw [link, childPC]
        exact caller_outside_prefix entry member
      obtain ⟨sameState, sameTrace⟩ := PrefixDeterminism.unique outside call.1 call'.1 call.2 call'.2
      cases sameState
      cases sameTrace
      obtain ⟨tail, traceEq, suffix⟩ := ih returned rest'
      exact ⟨tail, by rw [traceEq, List.append_assoc], suffix⟩

theorem Replay.unique {p : Placement} {initial : Machine} {base stop : Address} {s t u : Machine}
    {left right : List Event} (entry : Entry p initial base)
    (a : Replay base stop s left t) (b : Replay base stop s right u)
    (ta : t.regs.get? .PC = some stop) (tb : u.regs.get? .PC = some stop) : t = u ∧ left = right := by
  obtain ⟨tail, order, suffix⟩ := a.prefix entry ta b
  cases suffix with
  | done => exact ⟨rfl, by simpa using order⟩
  | next _ _ pc inside _ _ _ _ => exact (inside (Option.some.inj (pc.symm.trans tb))).elim
  | lan pc inside _ _ _ => exact (inside (Option.some.inj (pc.symm.trans tb))).elim
  | prefixCall pc inside _ _ _ => exact (inside (Option.some.inj (pc.symm.trans tb))).elim


theorem completed_exact {p : Placement} {s t : Machine} {base : Address} {trace : List Event}
    (entry : Entry p s base) (run : Replay base (returnPC s) s trace t)
    (returned : t.regs.get? .PC = some (returnPC s)) :
    Frame p s t ∧ t.regs.get? .x10 = some (result p s) ∧
    t.regs.get? .x2 = s.regs.get? .x2 ∧
    (∀ i < 13, Discv5.Bucket.RISCV64.savedGpr t i = Discv5.Bucket.RISCV64.savedGpr s i) := by
  obtain ⟨final, canonicalTrace, canonicalRun, frame, pc, value, sp, saved⟩ := function_run entry
  obtain ⟨eq, _⟩ := run.unique entry canonicalRun returned pc
  subst final
  exact ⟨frame, value, sp, saved⟩

theorem partial_bounded_by_completed {p : Placement} {s t u : Machine} {base : Address} {trace seen : List Event}
    (entry : Entry p s base) (run : Replay base (returnPC s) s trace t)
    (returned : t.regs.get? .PC = some (returnPC s)) (steps : Replay base (returnPC s) s seen u) :
    seen.length ≤ trace.length := by
  obtain ⟨tail, eq, _⟩ := run.prefix entry returned steps
  rw [eq, List.length_append]
  omega

end Discv5.IPFits.RISCV64
