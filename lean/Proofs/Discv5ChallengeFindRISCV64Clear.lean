import Proofs.Discv5ChallengeFindRISCV64Data

namespace Discv5.ChallengeFind.RISCV64

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Sail.ConcurrencyInterfaceV1.PreSail
open Discv5.Baseline Discv5.RISCV64.LinuxRAM
open Discv5.LogDistance.RISCV64 (Machine link)
open Discv5.Bucket.RISCV64 (Placement view patchWord patch_word_frame patch_word_outside
  OrdinaryWordWrite virtualWordWrite word_regs)
open Discv5.StoreBE.RISCV64 (patchRAM)
open Discv5.Model.ByteEqual.RISCV64 (region_contains_offset)

set_option maxRecDepth 5000
set_option maxHeartbeats 1400000
set_option linter.unusedSimpArgs false

def clearSent (p : Placement) (initial s : Machine) (i : Nat) : Machine :=
  patchWord s (p.physical (sentAddress p initial i)) 0

theorem clearMem_congr {p : Placement} {initial a b : Machine} (equal : a.mem = b.mem) (i : Nat) :
    (clearSent p initial a i).mem = (clearSent p initial b i).mem := by
  simp only [clearSent, patchWord]
  let step (r : Machine) (j : Nat) := Discv5.StoreBE.RISCV64.patchRAM r
    (p.physical (sentAddress p initial i) + BitVec.ofNat 64 j)
    ((0#64 >>> (8*j)).setWidth 8)
  change ((List.range 8).foldl step a).mem = ((List.range 8).foldl step b).mem
  generalize List.range 8 = indices
  induction indices generalizing a b with
  | nil => exact equal
  | cons j rests ih =>
    apply ih
    dsimp only [step, Discv5.StoreBE.RISCV64.patchRAM]
    rw [equal]

theorem Frame.clear {p : Placement} {initial s : Machine} {base : Address}
    (entry : Entry p initial base) (frame : Frame p initial s) {i : Nat} (listed : i < slotCount) :
    Frame p initial (clearSent p initial s i) := by
  let addr := sentAddress p initial i
  have back (j : Nat) (hj : j < 8) := entry.platform.sentContiguous i listed j hj
  have ram := patch_word_frame (s := s) (physical := p.physical addr) (value := 0)
    (fun j hj => by
      rw [← back j hj]
      exact (entry.platform.sentGrant i listed _ (region_contains_offset _ (sent_valid entry listed) j hj)).2)
  have kept (indices : List Nat) (start : Machine) : Kept start (indices.foldl
      (fun m j => patchRAM m (p.physical addr + BitVec.ofNat 64 j) ((0#64 >>> (8 * j)).setWidth 8)) start) := by
    induction indices generalizing start with
    | nil => exact .refl _
    | cons j tail ih =>
      have one : Kept start (patchRAM start (p.physical addr + BitVec.ofNat 64 j)
          ((0#64 >>> (8 * j)).setWidth 8)) := ⟨fun _ _ => rfl, rfl, rfl, rfl, rfl⟩
      exact one.trans (ih _)
  refine ⟨⟨frame.stable.1.trans (kept _ _), frame.stable.2.trans ram⟩, ?_⟩
  intro phys outside
  have same := patch_word_outside (s := s) (physical := p.physical addr) (value := 0) (addr := phys)
    (fun j hj equal => outside ⟨addr + BitVec.ofNat 64 j,
      .inr ⟨i, listed, region_contains_offset _ (sent_valid entry listed) j hj⟩, equal.trans (back j hj).symm⟩)
  exact same.trans (frame.outside _ outside)

theorem clear_read {p : Placement} {initial s : Machine} {base : Address}
    (entry : Entry p initial base) {i : Nat} (listed : i < slotCount) {a : Address}
    (footprint : InputCode base a ∨ InputData p initial a ∨ (stack initial).Contains a)
    (outside : ¬(sentLoan p initial i).Contains a) :
    (view p (clearSent p initial s i)).byteAt a = (view p s).byteAt a := by
  apply congrArg (fun b : Option (BitVec 8) => b.getD 0)
  apply patch_word_outside
  intro j hj eq
  have span := region_contains_offset _ (sent_valid entry listed) j hj
  rw [← entry.platform.sentContiguous i listed j hj] at eq
  exact entry.platform.sentDataApart _ _ footprint i listed span (fun same => outside (same.symm ▸ span)) eq

theorem clear_read_stack {p : Placement} {initial s : Machine} {base : Address}
    (entry : Entry p initial base) {i : Nat} (listed : i < slotCount)
    (intact : SpillIntact p initial s) : SpillIntact p initial (clearSent p initial s i) := by
  intro n hn
  apply Eq.trans (mappedBytes_equal _ _ _ 8 ?_) (intact n hn)
  intro j hj
  have stack := (spill_slot entry n hn).1 j hj
  exact clear_read entry listed (.inr (.inr stack)) (fun sent => sent_not_stack entry listed sent stack)

theorem clear_read_sent {p : Placement} {initial s : Machine} {base : Address}
    (entry : Entry p initial base) {i j : Nat} (listed : i < slotCount) (read : j < slotCount) :
    mappedBytes (view p (clearSent p initial s i)) (sentAddress p initial j) 8 =
      if j = i then 0#64 else mappedBytes (view p s) (sentAddress p initial j) 8 := by
  by_cases same : j = i
  · subst j
    rw [if_pos rfl]
    have octets (k : Nat) (hk : k < 8) :
        (view p (clearSent p initial s i)).byteAt (sentAddress p initial i + BitVec.ofNat 64 k) = 0#8 := by
      change ((patchWord s _ 0).mem[(p.physical (sentAddress p initial i + BitVec.ofNat 64 k)).toNat]?).getD 0 = _
      rw [entry.platform.sentContiguous i listed k hk, patch_word_byte _ _ _ _ hk]
      simp
    apply BitVec.eq_of_getLsbD_eq
    intro bit fit
    have byte : bit / 8 < 8 := by omega
    have within : bit % 8 < 8 := Nat.mod_lt _ (by decide)
    have split : 8 * (bit / 8) + bit % 8 = bit := by omega
    have octet := congrArg (fun b : BitVec 8 => b.getLsbD (bit % 8))
      (Discv5.IPLAN.RISCV64.mapped_octet (view p (clearSent p initial s i)) (sentAddress p initial i) (bit / 8) byte)
    dsimp only at octet
    rw [BitVec.getLsbD_extractLsb'] at octet
    simp only [within, decide_true, Bool.true_and, split] at octet
    rw [octet, octets _ byte]
    simp
  · rw [if_neg same]
    apply mappedBytes_equal
    intro k hk
    have span := region_contains_offset _ (sent_valid entry read) k hk
    exact clear_read entry listed (.inr (.inl (.inr (.inl (sent_inside_table entry read span)))))
      (fun hit => sent_disjoint entry listed read (Ne.symm same) _ hit span)

private theorem retire_clear {s : Machine} {address physical word : Address}
    (ram : OrdinaryWordWrite s address physical) (aligned : address.toNat % 8 = 0)
    (r20 : Gpr.read s .x20 = some word) (addressAt : word + 64#64 = address) :
    (executeScalar (.STORE (64, .Regidx 0, .Regidx 20, 8))).run s =
      .ok (.Retire_Success ()) (patchWord s physical 0) := by
  have read : (rX_bits (.Regidx 20#5)).run s = .ok word s := Gpr.run_read s .x20 word r20
  have unmasked := ram.unmasked
  have writes := virtualWordWrite ram aligned 0
  have write : (vmem_write (.Regidx 20) 64 8 0 (.Store .Data) false false false).run s =
      .ok (.Ok true) (patchWord s physical 0) := by
    simp only [EStateM.run] at read unmasked writes
    simp [vmem_write, get_transformed_data_addr, ext_data_get_addr, read, unmasked, writes, addressAt,
      SailME.run, PreSailME.run, ExceptT.run, ExceptT.mk, ExceptT.bind, ExceptT.bindCont,
      ExceptT.pure, ExceptT.lift, liftM, MonadLiftT.monadLift, MonadLift.monadLift,
      Functor.map, EStateM.map, EStateM.run, bind, EStateM.bind, pure, EStateM.pure]
    change vmem_write_addr (virtaddr.Virtaddr address) 8 (0#64) (.Store .Data) false false false s = _ at writes
    rw [writes]
    rfl
  have width : ((PreSail.assert (8 ≤b LeanRV64D.Functions.xlen_bytes)
      "extensions/I/base_insts.sail:320.28-320.29") : SailM Unit).run s = .ok () s := rfl
  have source : (rX_bits (.Regidx 0)).run s = .ok 0 s := Gpr.run_read s .zero 0 rfl
  change (execute_STORE 64 (.Regidx 0) (.Regidx 20) 8).run s = _
  simp only [execute_STORE, run_bind, run_pure, width, source]
  erw [show (Sail.BitVec.extractLsb (0#64) 63 0).setWidth 64 = 0#64 from rfl, write]
  rfl

theorem Cursor.clearAt {p : Placement} {initial s : Machine} {base : Address}
    (entry : Entry p initial base) (c : Cursor p initial base 30 s) {i : Nat} (listed : i < slotCount)
    (slot : s.regs.get? .x20 = some (slotAddress (table p initial) i)) :
    let t := put (clearSent p initial (prepared base 30 s) i) .PC (sitePC base 31)
    BodyReplay base (link initial) s [event base 30 (sentAddress p initial i)] t ∧ Cursor p initial base 31 t := by
  let u := prepared base 30 s
  have frame : Frame p initial u := c.frame.put .nextPC _ rfl
  have known : Gpr.read u .x20 = some (slotAddress (table p initial) i) := (read_put_other _ _ _ _ (by decide)).trans slot
  have native := retire_clear (entry.platform.sentWriteRam u frame.stable i listed) (marker_aligned entry listed) known rfl
  have atNext : (clearSent p initial u i).regs.get? .nextPC = some (sitePC base 31) := by
    rw [clearSent, word_regs]
    dsimp only [u, prepared]
    rw [read_put]
    congr 1
    change base + 80#64 + 4#64 = base + 84#64
    rw [BitVec.add_assoc]
    rfl
  have obs : effectiveAddress s (siteAt 30) = sentAddress p initial i := by
    change (s.regs.get? .x20).getD 0 + 64#64 = _
    rw [slot]
    rfl
  have trace := retire_at entry c.frame (site_mem 30) c.pc native atNext
  refine ⟨by simpa only [observed, event, obs] using trace,
    (frame.clear entry listed).put .PC _ rfl, read_put _ _ _,
    ?_, clear_read_stack entry listed c.memory⟩
  simp (config := {decide := true}) only [clearSent, word_regs, prepared, read_put_other, c.stack]

end Discv5.ChallengeFind.RISCV64
