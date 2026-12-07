import Proofs.Discv5ActionRISCV64Child
import Proofs.Discv5BucketRISCV64Restore

namespace Discv5.Action.RISCV64

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM
open Discv5.LogDistance.RISCV64 (Machine Site link)
open Discv5.Bucket.RISCV64 (Placement Access stack stackPointer slotAddress snapshot saveIndex savedGpr saved_put
  destination destination_type restoreValue view executeScalar)

set_option maxRecDepth 14000
set_option maxHeartbeats 1700000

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

private theorem restore_write (s : Machine) (i : Nat) (v : Address) (fit : i < 13) :
    (wX_bits (.Regidx (saveIndex i)) v).run s = .ok () (restoreValue s i v) := by
  match i with
  | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 | 10 | 11 | 12 => rfl
  | _ + 13 => omega

private theorem saved_read (s : Machine) (i : Nat) (fit : i < 13) :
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

def restorePC (base : Address) (n : Nat) : Address := base + BitVec.ofNat 64 (88 + 2 * n)

def restored (initial start : Machine) (base : Address) : Nat → Machine
  | 0 => start
  | n + 1 => put (restoreValue (put (restored initial start base n) .nextPC (restorePC base (n + 1))) n
      (snapshot initial n)) .PC (restorePC base (n + 1))

theorem restore_opcode (i : Nat) (fit : i < 13) :
    ∀ j : Fin 49, j.val = 34 + i →
      (siteAt j).offset = 88 + 2 * i ∧ (siteAt j).encoding.width = 2 ∧
        (siteAt j).scalar = .LOAD (BitVec.ofNat 12 (8 * i), .Regidx 2, .Regidx (saveIndex i), false, 8) := by
  intro j index
  have same : j = (⟨34 + i, by omega⟩ : Fin 49) := Fin.ext index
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

theorem restored_saved {p : Placement} {s start : Machine} {base : Address} {extent : Nat} (entry : Entry p extent s base)
    (n i : Nat) (limit : n ≤ 13) (hit : i < n) : savedGpr (restored s start base n) i = savedGpr s i := by
  induction n with
  | zero => omega
  | succ n ih =>
    unfold restored
    rw [saved_put .PC _ _ (.inl rfl), restore_saved _ _ _ _ (by omega) (by omega)]
    by_cases atEnd : i = n
    · rw [if_pos atEnd, ← atEnd]
      obtain ⟨v, known⟩ := entry.saved i (by omega)
      simp [snapshot, known]
    · rw [if_neg atEnd, saved_put .nextPC _ _ (.inr (.inl rfl))]
      exact ih (by omega) (by omega)

theorem restore_one {p : Placement} {s start : Machine} {base : Address} {extent : Nat}
    (entry : Entry p extent s base) (frame : Frame p s start) (atPC : start.regs.get? .PC = some (restorePC base 0))
    (stackReg : start.regs.get? .x2 = some (stack s).base) (spilled : ∀ i < 13, readWord p start (slotAddress s i) = snapshot s i)
    (n : Nat) (fit : n < 13) :
    let si : Fin 49 := ⟨34 + n, by omega⟩
    Replay base (link s) (restored s start base n)
      [Discv5.Bucket.RISCV64.observe (restorePC base n) (siteAt si) (slotAddress s n)] (restored s start base (n + 1)) := by
  intro si
  let here := restored s start base n
  let after := put here .nextPC (restorePC base (n + 1))
  obtain ⟨offset, width, scalar⟩ := restore_opcode n fit si rfl
  have nextEq : restorePC base n + 2#64 = restorePC base (n + 1) := by
    unfold restorePC
    rw [BitVec.add_assoc, show 2#64 = BitVec.ofNat 64 2 from rfl, ← BitVec.ofNat_add,
      show 88 + 2 * n + 2 = 88 + 2 * (n + 1) by omega]
  have addressAt : (stack s).base + (BitVec.ofNat 12 (8 * n)).signExtend 64 = slotAddress s n := by
    have imm : (BitVec.ofNat 12 (8 * n)).signExtend 64 = BitVec.ofNat 64 (8 * n) := by
      match n with
      | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 | 10 | 11 | 12 => rfl
      | _ + 13 => omega
    rw [imm]
    rfl
  have afterSP : after.regs.get? .x2 = some (stack s).base :=
    (read_put_other _ _ _ _ (by decide)).trans ((restored_keep s start base n .x2 (.inl rfl)).trans stackReg)
  have afterFrame := (restored_frame (base := base) frame n).put .nextPC (restorePC base (n + 1)) (by decide)
  have span : Span (stack s) ((stack s).base + (BitVec.ofNat 12 (8 * n)).signExtend 64) 8 := by
    rw [addressAt]
    exact (spill_slot entry n fit).1
  have aligned : ((stack s).base + (BitVec.ofNat 12 (8 * n)).signExtend 64).toNat % 8 = 0 := by
    rw [addressAt]
    exact (spill_slot entry n fit).2
  have readSP := Gpr.run_read after .x2 (stack s).base afterSP
  have read := load_word entry afterFrame (.Regidx 2) (stack s).base ((BitVec.ofNat 12 (8 * n)).signExtend 64)
    readSP (fun j hi => .inr (.inl (span j hi))) aligned
  have memory : after.mem = start.mem := restored_mem s start base n
  have stored := (readWord_congr p (slotAddress s n) memory).trans (spilled n fit)
  rw [addressAt] at read
  change (vmem_read _ _ _ _ _ _ _).run after = .ok (.Ok (readWord p after (slotAddress s n))) after at read
  rw [stored] at read
  have effect := execute_word_load _ (.Regidx 2) _ _ read (restore_write after n (snapshot s n) fit)
  have effectExact : (executeScalar (siteAt si).scalar).run
      (put here .nextPC (base + BitVec.ofNat 64 (siteAt si).offset + BitVec.ofNat 64 (siteAt si).encoding.width)) =
      .ok (.Retire_Success ()) (restoreValue after n (snapshot s n)) := by
    rw [scalar, offset, width]
    change (executeScalar _).run (put here .nextPC (restorePC base n + 2#64)) = _
    rw [nextEq]
    exact effect
  have pc : here.regs.get? .PC = some (base + BitVec.ofNat 64 (siteAt si).offset) := by
    rw [offset]
    exact restored_pc atPC n
  have nextPC : (restoreValue after n (snapshot s n)).regs.get? .nextPC = some (restorePC base (n + 1)) :=
    (restore_other _ _ _ _ (.inr (.inl rfl))).trans (read_put _ _ _)
  have step := retire_at entry (restored_frame (base := base) frame n) (site_mem si) pc effectExact nextPC
  have thisSP : stackPointer here = (stack s).base := by
    unfold stackPointer
    rw [(restored_keep s start base n .x2 (.inl rfl)).trans stackReg]
    rfl
  have touch : effectiveAddress here (siteAt si) = slotAddress s n := by
    unfold effectiveAddress
    rw [scalar]
    change (here.regs.get? .x2).getD 0 + (BitVec.ofNat 12 (8 * n)).signExtend 64 = _
    change (here.regs.get? .x2).getD 0 = _ at thisSP
    rw [thisSP, addressAt]
  change effectiveAddress (restored s start base n) (siteAt si) = slotAddress s n at touch
  simpa only [observed, touch, restorePC, offset, restored] using step

def restoreTrace (s : Machine) (base : Address) (n : Nat) (fit : n ≤ 13) : List Access :=
  (List.finRange n).map fun (i : Fin n) =>
    Discv5.Bucket.RISCV64.observe (restorePC base i) (siteAt ⟨34 + i, by have := i.isLt; omega⟩) (slotAddress s i)

theorem restore_path {p : Placement} {s start : Machine} {base : Address} {extent : Nat} (entry : Entry p extent s base)
    (frame : Frame p s start) (atPC : start.regs.get? .PC = some (restorePC base 0))
    (stackReg : start.regs.get? .x2 = some (stack s).base) (spilled : ∀ i < 13, readWord p start (slotAddress s i) = snapshot s i)
    (n : Nat) (fit : n ≤ 13) :
    Replay base (link s) start (restoreTrace s base n fit) (restored s start base n) := by
  induction n with
  | zero => exact .done _
  | succ n ih =>
    have first := ih (by omega)
    have next := restore_one entry frame atPC stackReg spilled n (by omega)
    have path := first.append next
    unfold restoreTrace at *
    rw [List.finRange_succ_last, List.map_append, List.map_map]
    exact path

end Discv5.Action.RISCV64
