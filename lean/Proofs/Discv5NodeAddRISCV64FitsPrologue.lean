import Proofs.Discv5NodeAddRISCV64FitsFlowEffect
import Proofs.Discv5NodeAddRISCV64StackDepthPath
import Proofs.Discv5IPFitsRISCV64RestTrace

namespace Discv5.NodeAdd.RISCV64

open LeanRV64D Discv5.Baseline Discv5.RISCV64.LinuxRAM
open Discv5.LogDistance.RISCV64 (Machine)
open Discv5.Bucket.RISCV64 (Placement Access)
open Discv5.SetEndpoint.RISCV64 (aligned_add)

set_option maxRecDepth 30000
set_option maxHeartbeats 4000000

private theorem fits_spill_geometry {p : Placement} {s : Machine} {base : Address}
    (entry : Discv5.IPFits.RISCV64.Entry p s (childPC base .fits)) {e : Access}
    (seen : e ∈ Discv5.IPFits.RISCV64.spillTrace p s (childPC base .fits) 13 (by decide)) :
    fitsDelta base e = 0#64 ∧ WordEventAligned e := by
  unfold Discv5.IPFits.RISCV64.spillTrace at seen
  obtain ⟨i,_,rfl⟩ := List.mem_map.mp seen
  have fit := i.isLt
  have index := Discv5.IPFits.RISCV64.spill_opcode i.val fit ⟨i + 1,by omega⟩ rfl
  have stack : (Discv5.IPFits.RISCV64.stack s).base.toNat % 8 = 0 := by
    change (Discv5.IPFits.RISCV64.stackPointer s - 112#64).toNat % 8 = 0
    rw [BitVec.sub_eq_add_neg]
    exact aligned_add (by decide) (by have := entry.stackAligned; omega) (by decide)
  constructor
  · have next : Discv5.IPFits.RISCV64.slotPC (childPC base .fits) i =
        childPC base .fits + BitVec.ofNat 64 (Discv5.IPFits.RISCV64.siteAt ⟨i+1,by omega⟩).offset := by
      rw [index.1]
      rfl
    rw [next,fits_event_delta (Discv5.IPFits.RISCV64.site_mem _),index.1]
    simp only [if_neg (show 2 + 2*(i : Nat) ≠ 0 by omega),if_neg (show 2 + 2*(i : Nat) ≠ 306 by omega)]
  · have align : ((BitVec.ofNat 12 (8*(i : Nat))).signExtend 64).toNat % 8 = 0 := by
      have enum : (i : Nat) = 0 ∨ (i : Nat) = 1 ∨ (i : Nat) = 2 ∨ (i : Nat) = 3 ∨ (i : Nat) = 4 ∨ (i : Nat) = 5 ∨
        (i : Nat) = 6 ∨ (i : Nat) = 7 ∨ (i : Nat) = 8 ∨ (i : Nat) = 9 ∨ (i : Nat) = 10 ∨ (i : Nat) = 11 ∨ (i : Nat) = 12 := by omega
      rcases enum with h | h | h | h | h | h | h | h | h | h | h | h | h <;> rw [h] <;> decide
    unfold WordEventAligned Discv5.IPFits.RISCV64.observed Discv5.IPFits.RISCV64.effectiveAddress
    simp only [index.2.2]
    rw [show Discv5.IPFits.RISCV64.datum
        (Discv5.IPFits.RISCV64.pushState p s (childPC base .fits) i) (.Regidx 2) =
        (Discv5.IPFits.RISCV64.stack s).base from by
      change ((Discv5.IPFits.RISCV64.pushState p s (childPC base .fits) i).regs.get? .x2).getD 0 = _
      rw [Discv5.IPFits.RISCV64.push_sp]
      rfl]
    simp only [Discv5.Bucket.RISCV64.observe,index.2.2]
    constructor
    · intro _ impossible
      cases impossible
    · intro a atAddr
      have same : (Discv5.IPFits.RISCV64.stack s).base + (BitVec.ofNat 12 (8*(i : Nat))).signExtend 64 = a := congrArg Prod.fst (Option.some.inj atAddr)
      rw [← same]
      exact aligned_add (by decide) stack align

theorem fits_prologue_shape {p : Placement} {s : Machine} {base : Address}
    (entry : Discv5.IPFits.RISCV64.Entry p s (childPC base .fits)) :
    ∃ t trace,
      Discv5.IPFits.RISCV64.BodyReplay (childPC base .fits) (Discv5.IPFits.RISCV64.returnPC s) s trace t ∧
      Discv5.IPFits.RISCV64.Cursor p s (childPC base .fits) 19 t ∧
      StackDepthPath (fitsDelta base) 144 trace 256 ∧ (∀ e ∈ trace, WordEventAligned e) ∧
      t.regs.get? .x26 = s.regs.get? .x10 ∧ t.regs.get? .x9 = s.regs.get? .x11 ∧
      t.regs.get? .x25 = some (Discv5.IPFits.RISCV64.stateBase p s) := by
  let f := childPC base .fits
  let spill := Discv5.IPFits.RISCV64.spillTrace p s f 13 (by decide)
  let setup := [Discv5.IPFits.RISCV64.callerEvent f 14, Discv5.IPFits.RISCV64.callerEvent f 15,
    Discv5.IPFits.RISCV64.callerEvent f 16, Discv5.IPFits.RISCV64.callerEvent f 17,
    Discv5.IPFits.RISCV64.callerEvent f 18 (Discv5.IPFits.RISCV64.context s)]
  let start := Discv5.IPFits.RISCV64.observed s f (Discv5.IPFits.RISCV64.siteAt 0)
  obtain ⟨args,save,cursor,context,candidate,_,_⟩ := Discv5.IPFits.RISCV64.save_arguments_exact entry
  let t := Discv5.IPFits.RISCV64.advanceData args (Discv5.IPFits.RISCV64.sitePC f 19)
    .x25 (Discv5.IPFits.RISCV64.stateBase p s)
  obtain ⟨read,prepared⟩ := Discv5.IPFits.RISCV64.read_context entry cursor context
  have actual : Discv5.IPFits.RISCV64.BodyReplay f (Discv5.IPFits.RISCV64.returnPC s) s
      (start :: (spill ++ setup)) t := by
    simpa only [List.append_assoc,List.singleton_append] using
      (Discv5.IPFits.RISCV64.entry_path entry).append (save.append read)
  have step : fitsDelta base start = -112#64 := by
    change (if f = f then -112#64 else if f = f + 306#64 then 112#64 else 0#64) = _
    rw [if_pos rfl]
  have setupDelta (e : Access) (seen : e ∈ setup) : fitsDelta base e = 0#64 := by
    simp only [setup,List.mem_cons,List.not_mem_nil,or_false] at seen
    rcases seen with rfl | rfl | rfl | rfl | rfl
    all_goals
      unfold fitsDelta stackDeltaAt
      have separate (a : Address) (first : a ≠ 0#64) (last : a ≠ 306#64) :
          (if f + a = f then -112#64 else if f + a = f + 306#64 then 112#64 else 0#64) = 0#64 := by
        have enter : f + a ≠ f := by
          intro h
          have equal := h.trans (BitVec.add_zero f).symm
          rw [BitVec.add_right_inj] at equal
          exact first equal
        have exit : f + a ≠ f + 306#64 := by
          intro h
          rw [BitVec.add_right_inj] at h
          exact last h
        rw [if_neg enter,if_neg exit]
      apply separate <;> decide
  have depth : StackDepthPath (fitsDelta base) 144 (start :: (spill ++ setup)) 256 :=
    .next (by decide) (by rw [step]; decide) (StackDepthPath.fixed (by decide) (fun e seen =>
      (List.mem_append.mp seen).elim (fun h => (fits_spill_geometry entry h).1) (setupDelta e)))
  refine ⟨t, _, actual, prepared, depth, ?_, ?_, ?_, ?_⟩
  · have quiet (ev : Access) (rd : ev.read = none) (wr : ev.write = none) : WordEventAligned ev := by
      unfold WordEventAligned
      rw [rd,wr]
      constructor <;> intro addr impossible <;> cases impossible
    intro e seen
    rcases List.mem_cons.mp seen with rfl | rest
    · exact quiet _ rfl rfl
    rcases List.mem_append.mp rest with spillHere | setupHere
    · exact (fits_spill_geometry entry spillHere).2
    · simp only [setup,List.mem_cons,List.not_mem_nil,or_false] at setupHere
      rcases setupHere with rfl | rfl | rfl | rfl | rfl
      all_goals try (exact quiet _ rfl rfl)
      constructor
      · intro a readAt
        change some (Discv5.IPFits.RISCV64.context s,8) = some (a,8) at readAt
        have eq : Discv5.IPFits.RISCV64.context s = a := congrArg Prod.fst (Option.some.inj readAt)
        rw [← eq]
        exact Discv5.IPFits.RISCV64.context_aligned entry
      · intro a impossible
        cases impossible
  · unfold t Discv5.IPFits.RISCV64.advanceData
    repeat rw [read_put_other _ _ _ _ (by decide)]
    exact context
  · unfold t Discv5.IPFits.RISCV64.advanceData
    repeat rw [read_put_other _ _ _ _ (by decide)]
    exact candidate
  · unfold t Discv5.IPFits.RISCV64.advanceData
    rw [read_put_other _ _ _ _ (by decide),read_put]

end Discv5.NodeAdd.RISCV64
