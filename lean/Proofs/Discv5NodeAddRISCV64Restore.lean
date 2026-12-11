import Proofs.Discv5NodeAddRISCV64Saved
import Proofs.Discv5NodeAddRISCV64Data
import Proofs.Discv5SetEndpointRISCV64RestoreRegister

namespace Discv5.NodeAdd.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM
open Discv5.LogDistance.RISCV64 (Machine)
open Discv5.Bucket.RISCV64 (Placement view savedGpr saved_put)
open Discv5.SetEndpoint.RISCV64 (destination destination_type restoreValue assignGPR_run)
set_option maxRecDepth 50000
set_option maxHeartbeats 4000000

private theorem destination_allowed (i : Nat) : volatile (destination i) = true := by
  match i with
  | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 | 10 | 11 | 12 | _ + 13 => rfl

private theorem destination_other (i : Nat) (r : Register)
    (other : r = .PC ∨ r = .nextPC ∨ r = .x2 ∨ r = .x10) : r ≠ destination i := by
  rcases other with rfl | rfl | rfl | rfl <;>
    match i with
    | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 | 10 | 11 | 12 => decide
    | _ + 13 => simp [destination]

private theorem restore_other (s : Machine) (i : Nat) (v : Address) (r : Register)
    (other : r = .PC ∨ r = .nextPC ∨ r = .x2 ∨ r = .x10) :
    (restoreValue s i v).regs.get? r = s.regs.get? r :=
  read_put_other _ _ _ _ (destination_other i r other)

theorem restore_write (s : Machine) (i : Nat) (v : Address) (fit : i < 13) :
    (wX_bits (.Regidx (saveIndex i)) v).run s = .ok () (restoreValue s i v) := by
  match i with
  | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 | 10 | 11 | 12 => rfl
  | _ + 13 => omega

theorem saved_read (s : Machine) (i : Nat) (fit : i < 13) :
    savedGpr s i = (s.regs.get? (destination i)).map (cast (destination_type i)) := by
  have identity (h : Address = Address) (x : Option Address) : x = x.map (cast h) := by
    cases x <;> rfl
  match i with
  | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 | 10 | 11 | 12 => exact identity _ _
  | _ + 13 => omega

private theorem destination_inj {i j : Nat} (a : i < 13) (b : j < 13) (same : destination i = destination j) : i = j := by
  have finite : ∀ i j : Fin 13, destination i = destination j → i = j := by decide
  exact congrArg Fin.val (finite ⟨i, a⟩ ⟨j, b⟩ same)

private theorem restore_saved (s : Machine) (i j : Nat) (value : Address) (fi : i < 13) (fj : j < 13) :
    savedGpr (restoreValue s i value) j = (if j = i then some value else savedGpr s j) := by
  by_cases hit : j = i
  · subst j
    rw [if_pos rfl, saved_read _ i fi, restoreValue, read_put]
    simp
  · rw [if_neg hit, saved_read _ j fj, saved_read _ j fj, restoreValue, read_put_other]
    exact fun eq => hit (destination_inj fj fi eq)

def restorePC (base : Address) (n : Nat) : Address := base + BitVec.ofNat 64 (324 + 2 * n)

def restored (initial start : Machine) (base : Address) : Nat → Machine
  | 0 => start
  | n + 1 => put (restoreValue (put (restored initial start base n) .nextPC (restorePC base (n + 1))) n
      (snapshot initial n)) .PC (restorePC base (n + 1))

theorem restore_opcode (i : Nat) (fit : i < 13) :
    ∀ j : SiteIndex, j.val = 110 + i →
      (siteAt j).offset = 324 + 2 * i ∧ (siteAt j).encoding.width = 2 ∧
        (siteAt j).scalar = .LOAD (BitVec.ofNat 12 (8 * i), .Regidx 2, .Regidx (saveIndex i), false, 8) := by
  intro j index
  have same : j = (⟨110 + i, by have : sites.length = 125 := rfl; omega⟩ : SiteIndex) := Fin.ext index
  rw [same]
  match i with
  | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 | 10 | 11 | 12 => exact ⟨rfl, rfl, rfl⟩
  | _ + 13 => omega

theorem restored_frame {p : Placement} {s start : Machine} {base : Address} (frame : Frame p s start)
    (n : Nat) : Frame p s (restored s start base n) := by
  induction n with
  | zero => exact frame
  | succ n ih =>
    exact (((ih.put .nextPC _ (by decide)).put (destination n) _ (destination_allowed n)).put .PC _ (by decide))

theorem restored_mem (s start : Machine) (base : Address) (n : Nat) : (restored s start base n).mem = start.mem := by
  induction n with
  | zero => rfl
  | succ n ih => exact ih

theorem restored_pc {s start : Machine} {base : Address} (known : start.regs.get? .PC = some (restorePC base 0))
    (n : Nat) : (restored s start base n).regs.get? .PC = some (restorePC base n) := by
  cases n
  · exact known
  · exact read_put _ _ _

theorem restored_keep (s start : Machine) (base : Address) (n : Nat) (r : Register)
    (other : r = .x2 ∨ r = .x10) : (restored s start base n).regs.get? r = start.regs.get? r := by
  induction n with
  | zero => rfl
  | succ n ih =>
    unfold restored
    rcases other with rfl | rfl
    · rw [read_put_other _ _ _ _ (by decide), restore_other _ _ _ _ (.inr (.inr (.inl rfl))),
        read_put_other _ _ _ _ (by decide), ih]
    · rw [read_put_other _ _ _ _ (by decide), restore_other _ _ _ _ (.inr (.inr (.inr rfl))),
        read_put_other _ _ _ _ (by decide), ih]

theorem restored_saved {p : Placement} {s start : Machine} {base : Address} {enr : EthLib.Networking.Enr.Enr} (entry : Entry p s base enr)
    (n i : Nat) (limit : n ≤ 13) (hit : i < n) : savedGpr (restored s start base n) i = savedGpr s i := by
  induction n with
  | zero => omega
  | succ n ih =>
    unfold restored
    rw [saved_put .PC _ _ (.inl rfl), restore_saved _ _ _ _ (by omega) (by omega)]
    by_cases atEnd : i = n
    · rw [if_pos atEnd, ← atEnd]
      obtain ⟨v, known⟩ := entry.saved i (by omega)
      simp [snapshot, Discv5.Bucket.RISCV64.snapshot, known]
    · rw [if_neg atEnd, saved_put .nextPC _ _ (.inr (.inl rfl))]
      exact ih (by omega) (by omega)

private theorem spill_immediate (i : Nat) (fit : i < 13) :
    (BitVec.ofNat 12 (8 * i)).signExtend 64 = BitVec.ofNat 64 (8 * i) := by
  match i with
  | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 | 10 | 11 | 12 => rfl
  | _ + 13 => omega

private theorem restore_assign (s : Machine) (i : Nat) (value : Address) (fit : i < 13) :
    Discv5.SetEndpoint.RISCV64.assignGPR s (.Regidx (saveIndex i)) value = restoreValue s i value := by
  have a := assignGPR_run s (.Regidx (saveIndex i)) value
  have b := restore_write s i value fit
  exact EStateM.Result.ok.inj (a.symm.trans b) |>.2

def restoreIndex (i : Nat) (fit : i < 13) : SiteIndex :=
  ⟨110 + i, by have : sites.length = 125 := rfl; omega⟩

theorem restore_one {p : Placement} {s start : Machine} {base : Address}
    {enr : EthLib.Networking.Enr.Enr} (entry : Entry p s base enr) (frame : Frame p s start)
    (atStart : start.regs.get? .PC = some (restorePC base 0)) (sp : start.regs.get? .x2 = some (localStack s).base)
    (words : SavedImage p s start) (n : Nat) (fit : n < 13) :
    let here := restored s start base n
    let index := restoreIndex n fit
    NativeStep base here (observed here (sitePC base index) (siteAt index)) (restored s start base (n+1)) := by
  let here := restored s start base n
  let i := restoreIndex n fit
  obtain ⟨offset, width, op⟩ := restore_opcode n fit i rfl
  have atPC : here.regs.get? .PC = some (sitePC base i) := by
    rw [sitePC, offset]
    exact restored_pc (s := s) atStart n
  have fall : fallPC base i = restorePC base (n + 1) := by
    unfold fallPC sitePC restorePC
    rw [offset, width, BitVec.add_assoc]
    change base + (BitVec.ofNat 64 (324 + 2 * n) + BitVec.ofNat 64 2) = _
    rw [← BitVec.ofNat_add, show 324 + 2 * n + 2 = 324 + 2 * (n + 1) by omega]
  have pointer : here.regs.get? .x2 = some (localStack s).base :=
    (restored_keep s start base n .x2 (.inl rfl)).trans sp
  obtain ⟨span, aligned⟩ := spill_slot entry n fit
  have word : mappedBytes (view p here) (savedSlot s n) 8 = snapshot s n := by
    have same : view p here = view p start := by
      unfold view
      rw [restored_mem]
    rw [same]
    exact words n fit
  have address : (localStack s).base + (BitVec.ofNat 12 (8 * n)).signExtend 64 = savedSlot s n := by
    rw [spill_immediate n fit]
    rfl
  have access : SpanOf (Readable p s) ((localStack s).base + (BitVec.ofNat 12 (8 * n)).signExtend 64) 8 := by
    rw [address]
    exact fun j hj => ⟨stack s, by simp [readRegions], span j hj⟩
  have step := load_dword entry (restored_frame frame n) i atPC (.Regidx 2) (.Regidx (saveIndex n))
    (BitVec.ofNat 12 (8 * n)) (localStack s).base op pointer access (address.symm ▸ aligned)
  dsimp only at step ⊢
  rw [address, word, registerStep, fall, restore_assign _ n _ fit] at step
  exact step

def epilogueTrace (s start : Machine) (base : Address) :
    (n : Nat) → n ≤ 13 → List Discv5.Bucket.RISCV64.Access
  | 0, _ => []
  | n+1, fit =>
    let current := restored s start base n
    let index := restoreIndex n (by omega)
    epilogueTrace s start base n (by omega) ++ [observed current (sitePC base index) (siteAt index)]

theorem restore_replay {p : Placement} {s start : Machine} {base : Address}
    {enr : EthLib.Networking.Enr.Enr} (entry : Entry p s base enr) (frame : Frame p s start)
    (atStart : start.regs.get? .PC = some (restorePC base 0)) (sp : start.regs.get? .x2 = some (localStack s).base)
    (words : SavedImage p s start) (n : Nat) (fit : n ≤ 13) :
    Replay base (continuation s) start (epilogueTrace s start base n fit) (restored s start base n) := by
  induction n with
  | zero => exact .done _
  | succ n ih =>
    let index := restoreIndex n (by omega)
    have pc : (restored s start base n).regs.get? .PC = some (sitePC base index) := by
      rw [sitePC, (restore_opcode n (by omega) index rfl).1]
      exact restored_pc atStart n
    exact (ih (by omega)).append (.next (caller_running entry index pc)
      (restore_one entry frame atStart sp words n (by omega)) (.done _))

theorem epilogue_length (s start : Machine) (base : Address) (n : Nat) (fit : n ≤ 13) :
    (epilogueTrace s start base n fit).length = n := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [epilogueTrace,List.length_append,List.length_singleton,ih]

end Discv5.NodeAdd.RISCV64
