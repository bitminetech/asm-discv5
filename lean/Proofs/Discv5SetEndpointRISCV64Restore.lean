import Proofs.Discv5SetEndpointRISCV64IPv6Second

namespace Discv5.SetEndpoint.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM
open Discv5.LogDistance.RISCV64 (Machine Site link)
open Discv5.RISCV64.LinkedFetch Sail.ConcurrencyInterfaceV1.PreSail
open Discv5.Bucket.RISCV64 (Placement view savedGpr saved_put)
set_option linter.unusedSimpArgs false
set_option maxRecDepth 4096
set_option maxHeartbeats 2500000

def destination (i : Nat) : Register :=
  ([.x1, .x8, .x9, .x18, .x19, .x20, .x21, .x22, .x23, .x24, .x25, .x26, .x27] : List Register)[i]?.getD .x1

theorem destination_type (i : Nat) : RegisterType (destination i) = Address := by
  match i with
  | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 | 10 | 11 | 12 | _ + 13 => rfl

def restoreValue (s : Machine) (i : Nat) (v : Address) : Machine :=
  put s (destination i) (cast (destination_type i).symm v)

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

def restorePC (base : Address) (n : Nat) : Address := base + BitVec.ofNat 64 (174 + 2 * n)

def restored (initial start : Machine) (base : Address) : Nat → Machine
  | 0 => start
  | n + 1 => put (restoreValue (put (restored initial start base n) .nextPC (restorePC base (n + 1))) n
      (snapshot initial n)) .PC (restorePC base (n + 1))

theorem restore_opcode (i : Nat) (fit : i < 13) :
    ∀ j : SiteIndex, j.val = 63 + i →
      (siteAt j).offset = 174 + 2 * i ∧ (siteAt j).encoding.width = 2 ∧
        (siteAt j).scalar = .LOAD (BitVec.ofNat 12 (8 * i), .Regidx 2, .Regidx (saveIndex i), false, 8) := by
  intro j index
  have same : j = (⟨63 + i, by omega⟩ : SiteIndex) := Fin.ext index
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

theorem restored_saved {p : Placement} {s start : Machine} {base : Address} (entry : Entry p s base)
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

private theorem restore_read_word {p : Placement} {initial s : Machine} {base : Address}
    (entry : Entry p initial base) (frame : Frame p initial s)
    (origin : Address) (imm : BitVec 12) (known : s.regs.get? .x2 = some origin)
    (width : ∀ i < 8, Readable initial base (origin + imm.signExtend 64 + BitVec.ofNat 64 i))
    (aligned : (origin + imm.signExtend 64).toNat % 8 = 0) :
    let addr := origin + imm.signExtend 64
    (vmem_read (.Regidx 2) (imm.signExtend 64) 8 (.Load .Data) false false false).run s =
      .ok (.Ok (mappedBytes (view p s) addr 8)) s := by
  let addr := origin + imm.signExtend 64
  have hit : Readable initial base addr := by
    simpa only [show BitVec.ofNat 64 0 = 0#64 by rfl, BitVec.add_zero] using width 0 (by decide)
  have ram := (entry.platform.readWord s frame.stable addr width aligned).ordinary
  obtain ⟨status, mode, atStatus, mprv, translation⟩ := entry.platform.dataProfile s frame.stable
  have user := (frame.stable.1.registers .cur_privilege rfl).trans entry.platform.user
  have low := word_vmem_from_RAM status mode atStatus mprv user translation ram aligned
  have address : (get_transformed_data_addr (.Regidx 2) (imm.signExtend 64) (.Load .Data) 8).run s =
      .ok (.Ext_DataAddr_OK (.Virtaddr addr)) s := by
    simp only [get_transformed_data_addr, ext_data_get_addr, run_bind, run_pure, (by simp [rX_bits,rX,Sail.BitVec.toNatInt,regval_from_reg, run_read s .x2 origin known] : (rX_bits (.Regidx 2)).run s = .ok origin s),
      run_map, entry.platform.addressUnmasked s frame.stable addr hit, addr]
  change (get_transformed_data_addr (.Regidx 2#5) (imm.signExtend 64) (.Load .Data) 8).run s =
    .ok (.Ext_DataAddr_OK (.Virtaddr addr)) s at address
  simp only [EStateM.run] at address low
  simp [vmem_read, SailME.run, PreSailME.run, ExceptT.run, ExceptT.mk,
    ExceptT.bind, ExceptT.bindCont, ExceptT.pure, ExceptT.lift, liftM,
    MonadLiftT.monadLift, MonadLift.monadLift, Functor.map, EStateM.map, EStateM.run,
    bind, EStateM.bind, pure, EStateM.pure, address, low, addr]

private theorem execute_word_load {s t : Machine} (imm : BitVec 12) (src dst : regidx) (value : Address)
    (grant : (vmem_read src (imm.signExtend 64) 8 (.Load .Data) false false false).run s =
      .ok (.Ok value) s)
    (written : (wX_bits dst value).run s = .ok () t) :
    (execute_LOAD imm src dst false 8).run s = .ok (.Retire_Success ()) t := by
  have checkWidth : ((LeanRV64D.assert (8 ≤b LeanRV64D.Functions.xlen_bytes)
      "extensions/I/base_insts.sail:289.28-289.29") : SailM Unit).run s = .ok () s := rfl
  simp only [execute_LOAD, run_bind, show sign_extend (m:=64) imm = imm.signExtend 64 from rfl]
  erw [checkWidth]
  dsimp only
  erw [grant]
  dsimp only
  simp only [run_bind, RETIRE_SUCCESS]
  erw [show extend_value false value = value from BitVec.signExtend_eq value, written]
  rfl

theorem restore_one {p : Placement} {s start : Machine} {base : Address}
    (entry : Entry p s base) (frame : Frame p s start) (atPC : start.regs.get? .PC = some (restorePC base 0))
    (stackReg : start.regs.get? .x2 = some (localStack s).base) (spilled : SpillIntact p s start)
    (n : Nat) (fit : n < 13) :
    let si : SiteIndex := ⟨63 + n, by omega⟩
    Replay p base (link s) (restored s start base n)
      [.caller (observation (restored s start base n) base si)] (restored s start base (n + 1)) := by
  intro si
  let here := restored s start base n
  let after := put here .nextPC (restorePC base (n + 1))
  obtain ⟨offset, width, scalar⟩ := restore_opcode n fit si rfl
  have nextEq : restorePC base n + 2#64 = restorePC base (n + 1) := by
    unfold restorePC
    rw [BitVec.add_assoc, show 2#64 = BitVec.ofNat 64 2 from rfl, ← BitVec.ofNat_add,
      show 174 + 2 * n + 2 = 174 + 2 * (n + 1) by omega]
  have addressAt : (localStack s).base + (BitVec.ofNat 12 (8 * n)).signExtend 64 = spillSlot s n := by
    have imm : (BitVec.ofNat 12 (8 * n)).signExtend 64 = BitVec.ofNat 64 (8 * n) := by
      match n with
      | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 | 10 | 11 | 12 => rfl
      | _ + 13 => omega
    rw [imm]
    rfl
  have afterSP : after.regs.get? .x2 = some (localStack s).base :=
    (read_put_other _ _ _ _ (by decide)).trans ((restored_keep s start base n .x2 (.inl rfl)).trans stackReg)
  have afterFrame := (restored_frame (base := base) frame n).put .nextPC (restorePC base (n + 1)) (by decide)
  have span : Span (stack s) ((localStack s).base + (BitVec.ofNat 12 (8 * n)).signExtend 64) 8 := by
    rw [addressAt]
    exact (spill_slot entry n fit).1
  have aligned : ((localStack s).base + (BitVec.ofNat 12 (8 * n)).signExtend 64).toNat % 8 = 0 := by
    rw [addressAt]
    exact (spill_slot entry n fit).2
  have reads : ∀ k < 8, Readable s base ((localStack s).base + (BitVec.ofNat 12 (8 * n)).signExtend 64 + BitVec.ofNat 64 k) := by
    intro k hk
    exact ⟨stack s,by simp [readRegions],span k hk⟩
  have read := restore_read_word entry afterFrame _ (BitVec.ofNat 12 (8 * n)) afterSP reads aligned
  have intact : SpillIntact p s after := spill_intact_memory spilled (restored_mem s start base n)
  have stored := saved_word_intact entry intact n fit
  rw [addressAt] at read
  change (vmem_read _ _ _ _ _ _ _).run after = .ok (.Ok (mappedBytes (view p after) (spillSlot s n) 8)) after at read
  rw [stored] at read
  have effect := execute_word_load (BitVec.ofNat 12 (8 * n)) (.Regidx 2) (.Regidx (saveIndex n)) _ read (restore_write after n (snapshot s n) fit)
  have effectExact : (executeScalar (siteAt si).scalar).run
      (put here .nextPC (base + BitVec.ofNat 64 (siteAt si).offset + BitVec.ofNat 64 (siteAt si).encoding.width)) =
      .ok (.Retire_Success ()) (restoreValue after n (snapshot s n)) := by
    rw [scalar, offset, width]
    change (execute_LOAD _ _ _ _ _).run _ = _
    change (execute_LOAD _ _ _ _ _).run (put here .nextPC (restorePC base n + 2#64)) = _
    rw [nextEq]
    exact effect
  have pc : here.regs.get? .PC = some (base + BitVec.ofNat 64 (siteAt si).offset) := by
    rw [offset]
    exact restored_pc atPC n
  have nextPC : (restoreValue after n (snapshot s n)).regs.get? .nextPC = some (restorePC base (n + 1)) :=
    (restore_other _ _ _ _ (.inr (.inl rfl))).trans (read_put _ _ _)
  have step := retire_at si entry (restored_frame (base := base) frame n) pc effectExact nextPC
  simpa only [observation, restored] using step

def restoreTrace (s start : Machine) (base : Address) (n : Nat) (fit : n ≤ 13) : List Event :=
  (List.finRange n).map fun (i : Fin n) =>
    .caller (observation (restored s start base i) base ⟨63 + i, by have := i.isLt; omega⟩)

theorem restore_path {p : Placement} {s start : Machine} {base : Address} (entry : Entry p s base)
    (frame : Frame p s start) (atPC : start.regs.get? .PC = some (restorePC base 0))
    (stackReg : start.regs.get? .x2 = some (localStack s).base) (spilled : SpillIntact p s start)
    (n : Nat) (fit : n ≤ 13) :
    Replay p base (link s) start (restoreTrace s start base n fit) (restored s start base n) := by
  induction n with
  | zero => exact .done _
  | succ n ih =>
    have first := ih (by omega)
    have next := restore_one entry frame atPC stackReg spilled n (by omega)
    have path := first.append next
    unfold restoreTrace at *
    rw [List.finRange_succ_last, List.map_append, List.map_map]
    exact path

end Discv5.SetEndpoint.RISCV64
