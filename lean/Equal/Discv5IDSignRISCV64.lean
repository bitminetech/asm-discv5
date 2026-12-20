import Requirements.Discv5IDSignRISCV64

namespace Discv5.IDSign.RISCV64

open LeanRV64D
open Crypto.RISCV64 Crypto.RISCV64.SailPort

open Discv5.Imported.Secp256k1Sign.Supplier (status)
set_option maxRecDepth 30000
set_option maxHeartbeats 4500000
attribute [local irreducible] IDSign.reference

theorem scheduled_pair {linked : LinkLayout} (a b : Invocation linked)
    (ea : a.Environment) (eb : b.Environment) (ta tb : Nat) (same : a.Public b) :
    ∃ outA outB logicalA logicalB trace steps,
      a.Scheduled ea ta trace steps outA logicalA ∧ b.Scheduled eb tb trace steps outB logicalB := by
  obtain ⟨trace,cost,outA,outB,logicalA,logicalB,left,right⟩ :=
    a.resources.public b.resources ea.peers eb.peers ta tb
      (schedule := ea.memory) (scheduleB := eb.memory) ea.rights eb.rights same.1 same.2
  exact ⟨outA,outB,logicalA,logicalB,trace,cost,
    ⟨left,left.first_return a.resources a.covered a.continuationApart⟩,
    ⟨right,right.first_return b.resources b.covered b.continuationApart⟩⟩

theorem run_scheduled {linked : LinkLayout} (c : Invocation linked) (env : c.Environment) (tick : Nat) :
    ∃ out logical trace steps, c.Scheduled env tick trace steps out logical := by
  obtain ⟨out,_,logical,_,trace,cost,first,_⟩ := scheduled_pair c c env env tick tick
    ⟨⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩,rfl⟩
  exact ⟨out,logical,trace,cost,first⟩

theorem layout_equal (linked : LinkLayout) : Discv5.Baseline.Equal (layoutRequirements linked) where
  reference := by
    intro c env tick
    obtain ⟨out,logical,trace,cost,h⟩ := run_scheduled c env tick
    have result := h.1.post.2.2.2
    exact ⟨out,logical,trace,cost,h,result.code,result.failure,result.success⟩
  abi := by
    intro c env tick
    obtain ⟨out,logical,trace,cost,h⟩ := run_scheduled c env tick
    have result := h.1.post.2.2.2
    exact ⟨out,logical,trace,cost,h,result.abi,result.s8,result.s9,h.1.post.2.1⟩
  memorySafety := by
    intro c env tick
    obtain ⟨out,logical,trace,cost,h⟩ := run_scheduled c env tick
    have result := h.1.post.2.2.2
    exact ⟨out,logical,trace,cost,h,h.1.within c.resources c.covered,h.1.post.2.2.1,
      result.permissions,result.frame⟩
  termination := by
    intro c env tick
    obtain ⟨out,logical,trace,cost,h⟩ := run_scheduled c env tick
    exact ⟨out,logical,trace,cost,h,h.1.budget⟩
  concurrency := by
    intro c env tick
    obtain ⟨out,logical,trace,cost,h⟩ := run_scheduled c env tick
    exact ⟨out,logical,trace,cost,h,h.1.race_free c.resources c.covered⟩
  publicTrace := scheduled_pair
  disclosure := by
    intro c env tick
    obtain ⟨out,logical,trace,cost,h⟩ := run_scheduled c env tick
    have result := h.1.post.2.2.2
    refine ⟨out,logical,trace,cost,h,⟨result.failure,result.success⟩,?_⟩
    intro failed
    apply result.failure
    rw [result.code] at failed
    cases answer : reference (inputs c.cpu) with
    | error => rfl
    | ok => rw [answer] at failed; exact (failed rfl).elim
  timing := by
    intro a b ea eb ta tb cost same
    obtain ⟨outA,outB,logicalA,logicalB,trace,steps,left,right⟩ := scheduled_pair a b ea eb ta tb same
    exact ⟨outA,outB,logicalA,logicalB,trace,trace,steps,steps,left,right,rfl⟩
  effects := by
    intro c env tick
    obtain ⟨out,logical,trace,cost,h⟩ := run_scheduled c env tick
    exact ⟨out,logical,trace,cost,h,h.1.effects⟩

end Discv5.IDSign.RISCV64

namespace RISCV64.discv5_id_sign

open Discv5.IDSign.RISCV64 (layout_equal)

theorem equal : Discv5.Baseline.Equal requirements where
  reference layout := (layout_equal layout).reference
  abi layout := (layout_equal layout).abi
  memorySafety layout := (layout_equal layout).memorySafety
  termination layout := (layout_equal layout).termination
  concurrency layout := (layout_equal layout).concurrency
  publicTrace layout := (layout_equal layout).publicTrace
  disclosure layout := (layout_equal layout).disclosure
  timing layout := (layout_equal layout).timing
  effects layout := (layout_equal layout).effects

end RISCV64.discv5_id_sign
