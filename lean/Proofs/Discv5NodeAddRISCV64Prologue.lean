import Proofs.Discv5NodeAddRISCV64Stack
import Proofs.Discv5NodeAddRISCV64Decode

noncomputable section
namespace Discv5.NodeAdd.RISCV64

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM
open Discv5.LogDistance.RISCV64 (Machine)
open Discv5.Bucket.RISCV64 (Placement savedGpr saved_put patchWord word_regs OrdinaryWordWrite run_store_word)
set_option maxRecDepth 50000
set_option maxHeartbeats 10000000

abbrev saveIndex := Discv5.Bucket.RISCV64.saveIndex
abbrev snapshot := Discv5.Bucket.RISCV64.snapshot

def spillMemory (p : Placement) (s : Machine) : Nat → Machine
  | 0 => s
  | n+1 => patchWord (spillMemory p s n) (p.physical (savedSlot s n)) (snapshot s n)

def slotPC (base : Address) (n : Nat) : Address := base + BitVec.ofNat 64 (2 + 2 * n)

def pushState (p : Placement) (s : Machine) (base : Address) : Nat → Machine
  | 0 => allocated s base
  | n+1 =>
    let following := slotPC base (n+1)
    let before := put (pushState p s base n) .nextPC following
    let stored := patchWord before (p.physical (savedSlot s n)) (snapshot s n)
    put stored .PC following

theorem spill_frame {p : Placement} {s : Machine} {base : Address} {enr : EthLib.Networking.Enr.Enr}
    (entry : Entry p s base enr) (n : Nat) (fit : n ≤ 13) : Frame p s (spillMemory p s n) := by
  induction n with
  | zero => exact .refl p s
  | succ n ih =>
    obtain ⟨span, aligned⟩ := spill_slot entry n (by omega)
    exact (ih (by omega)).patchWord entry (snapshot s n)
      (fun i hi => ⟨stack s,by simp [writeRegions],span i hi⟩) aligned

theorem prologue_frame {p : Placement} {s : Machine} {base : Address} {enr : EthLib.Networking.Enr.Enr}
    (entry : Entry p s base enr) (n : Nat) (fit : n ≤ 13) : Frame p s (pushState p s base n) := by
  induction n with
  | zero =>
    exact (((Frame.refl p s).put .nextPC _ (by decide)).put .x2 _ (by decide)).put .PC _ (by decide)
  | succ n ih =>
    obtain ⟨span, aligned⟩ := spill_slot entry n (by omega)
    exact (((ih (by omega)).put .nextPC _ (by decide)).patchWord entry (snapshot s n)
      (fun i hi => ⟨stack s,by simp [writeRegions],span i hi⟩) aligned).put .PC _ (by decide)

private theorem run_saved_reg (s : Machine) (i : Nat) (fit : i < 13) (v : Address)
    (known : savedGpr s i = some v) :
    (rX_bits (.Regidx (saveIndex i))).run s = .ok v s := by
  have cases : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨
      i = 7 ∨ i = 8 ∨ i = 9 ∨ i = 10 ∨ i = 11 ∨ i = 12 := by omega
  rcases cases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    simp only [savedGpr] at known <;>
    simp [saveIndex, rX_bits, rX, Sail.BitVec.toNatInt, regval_from_reg]
  · exact run_read s .x1 v known
  · exact run_read s .x8 v known
  · exact run_read s .x9 v known
  · exact run_read s .x18 v known
  · exact run_read s .x19 v known
  · exact run_read s .x20 v known
  · exact run_read s .x21 v known
  · exact run_read s .x22 v known
  · exact run_read s .x23 v known
  · exact run_read s .x24 v known
  · exact run_read s .x25 v known
  · exact run_read s .x26 v known
  · exact run_read s .x27 v known

private theorem saved_word_unchanged (s : Machine) (addr value : Address) (i : Nat) :
    savedGpr (patchWord s addr value) i = savedGpr s i := by
  have same := word_regs s addr value
  match i with
  | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 | 10 | 11 | 12 =>
    simp only [savedGpr, same]
  | _ + 13 => rfl

theorem saved_values_equal (p : Placement) (s : Machine) (base : Address) (n i : Nat) :
    savedGpr (pushState p s base n) i = savedGpr s i := by
  induction n with
  | zero => simp only [pushState, allocated, saved_put .PC _ _ (.inl rfl),
      saved_put .x2 _ _ (.inr (.inr rfl)), saved_put .nextPC _ _ (.inr (.inl rfl))]
  | succ n ih => simp only [pushState, saved_put .PC _ _ (.inl rfl),
      saved_word_unchanged, saved_put .nextPC _ _ (.inr (.inl rfl)), ih]

theorem snapshot_ready {p : Placement} {s : Machine} {base : Address} {enr : EthLib.Networking.Enr.Enr} (entry : Entry p s base enr)
    (current : Machine) (i : Nat) (fit : i < 13)
    (agrees : savedGpr current i = savedGpr s i) :
    (rX_bits (.Regidx (saveIndex i))).run current = .ok (snapshot s i) current := by
  obtain ⟨value, known⟩ := entry.saved i fit
  have valueEq : snapshot s i = value := by simp [snapshot, Discv5.Bucket.RISCV64.snapshot, known]
  rw [valueEq]
  exact run_saved_reg current i fit value (agrees.trans known)

theorem spill_opcode (i : Nat) (fit : i < 13) :
    ∀ j : SiteIndex, j.val = i + 1 →
      (siteAt j).offset = 2 + 2 * i ∧ (siteAt j).encoding.width = 2 ∧
      (siteAt j).scalar = .STORE (BitVec.ofNat 12 (8 * i), .Regidx (saveIndex i), .Regidx 2, 8) := by
  intro j index
  have same : j = (⟨i + 1, by have : sites.length = 125 := rfl; omega⟩ : SiteIndex) := Fin.ext index
  rw [same]
  have cases : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨
      i = 7 ∨ i = 8 ∨ i = 9 ∨ i = 10 ∨ i = 11 ∨ i = 12 := by omega
  rcases cases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    exact ⟨rfl, rfl, rfl⟩

theorem push_pc (place : Placement) (s : Machine) (base : Address) (n : Nat) :
    (pushState place s base n).regs.get? .PC = some (slotPC base n) := by
  cases n <;> exact read_put _ _ _

theorem push_sp (place : Placement) (s : Machine) (base : Address) (n : Nat) :
    (pushState place s base n).regs.get? .x2 = some (localStack s).base := by
  induction n with
  | zero =>
    unfold pushState allocated
    rw [read_put_other _ _ _ _ (by decide), read_put]
  | succ n ih =>
    unfold pushState
    rw [read_put_other _ _ _ _ (by decide), word_regs, read_put_other _ _ _ _ (by decide)]
    exact ih

theorem spill_one {p : Placement} {s : Machine} {base : Address} {enr : EthLib.Networking.Enr.Enr}
    (entry : Entry p s base enr) (n : Nat) (fit : n < 13) :
    let index : SiteIndex := ⟨n + 1, by have : sites.length = 125 := rfl; omega⟩
    NativeStep base (pushState p s base n)
      (observed (pushState p s base n) (slotPC base n) (siteAt index)) (pushState p s base (n + 1)) := by
  intro index
  let here := pushState p s base n
  let advanced := put here .nextPC (slotPC base (n + 1))
  have ⟨offset, width, op⟩ := spill_opcode n fit index rfl
  have sitePC : base + BitVec.ofNat 64 (siteAt index).offset = slotPC base n := by
    rw [offset]
    rfl
  have pc : here.regs.get? .PC = some (base + BitVec.ofNat 64 (siteAt index).offset) := by
    rw [sitePC]
    exact push_pc p s base n
  have next : slotPC base n + 2#64 = slotPC base (n + 1) := by
    unfold slotPC
    rw [BitVec.add_assoc]
    change base + (BitVec.ofNat 64 (2 + 2 * n) + BitVec.ofNat 64 2) = _
    rw [← BitVec.ofNat_add, show 2 + 2 * n + 2 = 2 + 2 * (n + 1) by omega]
  have advancedFrame : Frame p s advanced :=
    (prologue_frame entry n (by omega)).put .nextPC _ (by decide)
  have pointer : advanced.regs.get? .x2 = some (localStack s).base := by
    change (put here .nextPC _).regs.get? .x2 = _
    rw [read_put_other _ _ _ _ (by decide)]
    exact push_sp p s base n
  have snapshotRead : (rX_bits (.Regidx (saveIndex n))).run advanced = .ok (snapshot s n) advanced := by
    apply snapshot_ready entry advanced n fit
    change savedGpr (put here .nextPC _) n = _
    rw [saved_put .nextPC _ _ (.inr (.inl rfl))]
    exact saved_values_equal p s base n n
  have imm (number : Nat) (small : number < 2048) :
      sign_extend (m := 64) (BitVec.ofNat 12 number) = BitVec.ofNat 64 number := by
    change (BitVec.ofNat 12 number).signExtend 64 = BitVec.ofNat 64 number
    have lb : (BitVec.ofNat 12 number).msb = false := by
      have reduced : (BitVec.ofNat 12 number).toNat = number := by
        rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
      apply Bool.eq_false_iff.mpr
      intro high
      have ge := BitVec.msb_eq_true_iff_two_mul_ge.mp high
      rw [reduced] at ge
      omega
    rw [BitVec.signExtend_eq_setWidth_of_msb_false lb]
    exact BitVec.setWidth_ofNat_of_le_of_lt (by decide) (by omega)
  obtain ⟨span, aligned⟩ := spill_slot entry n fit
  have wordEffect : (Discv5.NodeFind.RISCV64.executeScalar (siteAt index).scalar).run advanced =
      .ok (.Retire_Success ()) (patchWord advanced (p.physical (savedSlot s n)) (snapshot s n)) := by
    rw [op]
    change (execute_STORE _ _ _ _).run _ = _
    have ram := entry.platform.writeRAM advanced advancedFrame.1 (savedSlot s n) 8 (.inr (.inr rfl))
      (fun i hi => ⟨stack s, by simp [writeRegions], span i hi⟩) aligned
    have wordRAM : OrdinaryWordWrite advanced (savedSlot s n) (p.physical (savedSlot s n)) :=
      ⟨ram.trans, ram.permit, ram.data, ram.unmasked, ram.mstatus, ram.user, ram.translationMode⟩
    apply run_store_word _ _ wordRAM aligned pointer _ snapshotRead
    rw [imm (8 * n) (by omega)]
    rfl
  have effect : (Discv5.NodeFind.RISCV64.executeScalar (siteAt index).scalar).run
      (put here .nextPC (fallPC base index)) =
      .ok (.Retire_Success ()) (patchWord advanced (p.physical (savedSlot s n)) (snapshot s n)) := by
    unfold fallPC NodeAdd.RISCV64.sitePC
    rw [sitePC, width]
    change (Discv5.NodeFind.RISCV64.executeScalar (siteAt index).scalar).run (put here .nextPC (slotPC base n + 2#64)) = _
    rw [next]
    exact wordEffect
  have nextPC : (patchWord advanced (p.physical (savedSlot s n)) (snapshot s n)).regs.get? .nextPC =
      some (slotPC base (n + 1)) := by
    rw [word_regs]
    exact read_put _ _ _
  have fetched := retire_at index entry (prologue_frame entry n (by omega)) pc effect nextPC
  unfold NodeAdd.RISCV64.sitePC at fetched
  rw [sitePC] at fetched
  exact fetched

theorem caller_running {p : Placement} {s t : Machine} {base : Address}
    {enr : EthLib.Networking.Enr.Enr} (entry : Entry p s base enr) (i : SiteIndex)
    (pc : t.regs.get? .PC = some (sitePC base i)) :
    t.regs.get? .PC ≠ some (continuation s) := by
  intro stopped
  have equal := Option.some.inj (pc.symm.trans stopped)
  apply entry.linkOutside
  refine ⟨callerCode base, by simp [codeRegions], equal ▸ ?_⟩
  apply Discv5.RISCV64.LinkedFetch.offset_in_region (entry.textValid (callerCode base) (by simp [codeRegions]))
  have fit := (image_site (listed i)).1.2
  have length : Image.riscv64.length = 354 := by decide +kernel
  change (siteAt i).offset < 356
  omega

def prologueTrace (p : Placement) (s : Machine) (base : Address) :
    (n : Nat) → n ≤ 13 → List Discv5.Bucket.RISCV64.Access
  | 0, _ => [observed s (sitePC base ⟨0, by decide⟩) (siteAt ⟨0, by decide⟩)]
  | n+1, fit => prologueTrace p s base n (by omega) ++
    [observed (pushState p s base n) (slotPC base n) (siteAt ⟨n + 1, by
      have : sites.length = 125 := rfl
      omega⟩)]

theorem prologue_replay {p : Placement} {s : Machine} {base : Address}
    {enr : EthLib.Networking.Enr.Enr} (entry : Entry p s base enr) (n : Nat) (fit : n ≤ 13) :
    Replay base (continuation s) s (prologueTrace p s base n fit) (pushState p s base n) := by
  induction n with
  | zero =>
    have pc : s.regs.get? .PC = some (sitePC base ⟨0, by decide⟩) := by
      change s.regs.get? .PC = some (base + 0#64)
      simpa using entry.pc
    exact .next (caller_running entry _ pc) (allocate entry) (.done _)
  | succ n ih =>
    let index : SiteIndex := ⟨n + 1, by have : sites.length = 125 := rfl; omega⟩
    have pc : (pushState p s base n).regs.get? .PC = some (sitePC base index) := by
      rw [sitePC, (spill_opcode n (by omega) index rfl).1]
      exact push_pc p s base n
    exact (ih (by omega)).append (.next (caller_running entry index pc)
      (spill_one entry n (by omega)) (.done _))

theorem prologue_length (p : Placement) (s : Machine) (base : Address) (n : Nat) (fit : n ≤ 13) :
    (prologueTrace p s base n fit).length = n + 1 := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [prologueTrace,List.length_append,List.length_singleton,ih]

end Discv5.NodeAdd.RISCV64
