import Proofs.Discv5PacketEncodeRISCV64Spills
import Proofs.Discv5BucketRISCV64Return

namespace Discv5.PacketEncode.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM Discv5.RISCV64.LinkedFetch
open Discv5.LogDistance.RISCV64 (Machine Site Encoding link)
open Discv5.Bucket.RISCV64 (Placement view stackPointer savedGpr Stable)
open Sail.ConcurrencyInterfaceV1.PreSail
open Discv5.NodeFind.RISCV64 (executeScalar)
open Discv5.IPLAN.RISCV64 (word_vmem_from_RAM)
open Discv5.Bucket.RISCV64 (volatile saveIndex snapshot saved_put execute_stack_load
  advance advanceData add_immediate put_replace)

set_option maxRecDepth 35000
set_option maxHeartbeats 3500000

variable {linked : LinkedImage}

/-- Only the saved slots must retain their values across the callees.
The frame for the final 17 retirements starts after their last write. -/
structure RestoreEntry (linked : LinkedImage) (p : Placement) (initial start : Machine) (base : Address) : Prop where
  ready : ∀ t, Stable p start t → t.mem = start.mem → Ready linked p t base (link initial)
  user : start.regs.get? .cur_privilege = some .User
  readAddress : ∀ t, Stable p start t → ∀ addr, (stack initial).Contains addr →
    (transform_effective_address (.Virtaddr addr) (.Load .Data)).run t = .ok (.Virtaddr addr) t
  dataProfile : ∀ t, Stable p start t → ∃ status mode,
    t.regs.get? .mstatus = some status ∧ _get_Mstatus_MPRV status = 0#1 ∧
    (translationMode .User).run t = .ok mode t
  stackReadRam : ∀ t, Stable p start t → ∀ a, Span (stack initial) a 8 → a.toNat % 8 = 0 →
    ReadAt (view p t) t a (p.physical a) 8 (.Load .Data)
  words : ∀ n < 13, mappedBytes (view p start) (slotAddress initial n) 8 = snapshot initial n
  linkReg : initial.regs.get? .x1 = some (link initial)
  linkAligned : (link initial).toNat % 2 = 0

theorem load_stack_word {p : Placement} {initial start s : Machine} {base : Address} (entry : RestoreEntry linked p initial start base)
    (frame : Frame p start s) (pointer off : Address) (reg : s.regs.get? .x2 = some pointer)
    (span : Span (stack initial) (pointer + off) 8) (aligned : (pointer + off).toNat % 8 = 0) :
    (vmem_read (.Regidx 2) off 8 (.Load .Data) false false false).run s =
      .ok (.Ok (mappedBytes (view p s) (pointer + off) 8)) s := by
  have first : (stack initial).Contains (pointer + off) := by simpa using span 0 (by decide)
  have read : (rX_bits (.Regidx 2)).run s = .ok pointer s := by
    simp [rX_bits, rX, Sail.BitVec.toNatInt, regval_from_reg, run_read s .x2 pointer reg]
  have addr : (get_transformed_data_addr (.Regidx 2#5) off (.Load .Data) 8).run s =
      .ok (.Ext_DataAddr_OK (.Virtaddr (pointer + off))) s := by
    change (get_transformed_data_addr (.Regidx 2) off (.Load .Data) 8).run s = _
    simp only [get_transformed_data_addr, ext_data_get_addr, run_bind, run_pure, read,
      entry.readAddress s frame.stable _ first]
  obtain ⟨status, mode, atStatus, mprv, translation⟩ := entry.dataProfile s frame.stable
  have user := (frame.stable.1.registers .cur_privilege rfl).trans entry.user
  have ram := (entry.stackReadRam s frame.stable _ span aligned).ordinary
  have value := word_vmem_from_RAM status mode atStatus mprv user translation ram aligned
  simp only [EStateM.run] at addr value
  simp [vmem_read, SailME.run, PreSailME.run, ExceptT.run, ExceptT.mk,
    ExceptT.bind, ExceptT.bindCont, ExceptT.pure, ExceptT.lift, liftM,
    MonadLiftT.monadLift, MonadLift.monadLift, Functor.map, EStateM.map, EStateM.run,
    bind, EStateM.bind, pure, EStateM.pure, addr, value]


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

def restorePC (base : Address) (n : Nat) : Address := base + BitVec.ofNat 64 (498 + 2 * n)

def restored (initial start : Machine) (base : Address) : Nat → Machine
  | 0 => start
  | n + 1 => put (restoreValue (put (restored initial start base n) .nextPC (restorePC base (n + 1))) n
      (snapshot initial n)) .PC (restorePC base (n + 1))

theorem restore_opcode (linked : LinkedImage) (i : Nat) (fit : i < 13) :
    ∀ j : SiteIndex, j.val = 159 + i →
      (siteAt linked j).offset = 498 + 2 * i ∧ (siteAt linked j).encoding.width = 2 ∧
        (siteAt linked j).scalar = .LOAD (BitVec.ofNat 12 (8 * i), .Regidx 2, .Regidx (saveIndex i), false, 8) := by
  intro j index
  have same : j = (⟨159 + i, by omega⟩ : SiteIndex) := Fin.ext index
  rw [same]
  match i with
  | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 | 10 | 11 | 12 => exact ⟨rfl, rfl, rfl⟩
  | _ + 13 => omega

theorem restored_frame {p : Placement} (s start : Machine) (base : Address)
    (n : Nat) : Frame p start (restored s start base n) := by
  induction n with
  | zero => exact .refl _ _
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

theorem restored_saved {p : Placement} {s start : Machine} {base : Address} (entry : SaveEntry linked p s base (link s))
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

theorem restore_one {p : Placement} {s start : Machine} {base : Address}
    (entry : SaveEntry linked p s base (link s)) (post : RestoreEntry linked p s start base) (atPC : start.regs.get? .PC = some (restorePC base 0))
    (stackReg : start.regs.get? .x2 = some (stack s).base)
    (n : Nat) (fit : n < 13) :
    let si : SiteIndex := ⟨159 + n, by omega⟩
    BodyReplay linked base (link s) (restored s start base n)
      [(restored s start base n,siteAt linked si)] (restored s start base (n + 1)) := by
  intro si
  let here := restored s start base n
  let after := put here .nextPC (restorePC base (n + 1))
  obtain ⟨offset, width, scalar⟩ := restore_opcode linked n fit si rfl
  have nextEq : restorePC base n + 2#64 = restorePC base (n + 1) := by
    unfold restorePC
    rw [BitVec.add_assoc, show 2#64 = BitVec.ofNat 64 2 from rfl, ← BitVec.ofNat_add,
      show 498 + 2 * n + 2 = 498 + 2 * (n + 1) by omega]
  have addressAt : (stack s).base + (BitVec.ofNat 12 (8 * n)).signExtend 64 = slotAddress s n := by
    have imm : (BitVec.ofNat 12 (8 * n)).signExtend 64 = BitVec.ofNat 64 (8 * n) := by
      match n with
      | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 | 10 | 11 | 12 => rfl
      | _ + 13 => omega
    rw [imm]
    rfl
  have afterSP : after.regs.get? .x2 = some (stack s).base :=
    (read_put_other _ _ _ _ (by decide)).trans ((restored_keep s start base n .x2 (.inl rfl)).trans stackReg)
  have afterFrame := (restored_frame (p := p) s start base n).put .nextPC (restorePC base (n + 1)) (by decide)
  have span : Span (stack s) ((stack s).base + (BitVec.ofNat 12 (8 * n)).signExtend 64) 8 := by
    rw [addressAt]
    exact (spill_slot entry n fit).1
  have aligned : ((stack s).base + (BitVec.ofNat 12 (8 * n)).signExtend 64).toNat % 8 = 0 := by
    rw [addressAt]
    exact (spill_slot entry n fit).2
  have read := load_stack_word post afterFrame _ ((BitVec.ofNat 12 (8 * n)).signExtend 64) afterSP
    span aligned
  have mem : after.mem = start.mem := restored_mem s start base n
  have eq : view p after = view p start := by simp only [view, mem]
  have stored : mappedBytes (view p after) (slotAddress s n) 8 = snapshot s n := by
    rw [eq]; exact post.words n fit
  rw [addressAt] at read
  change (vmem_read _ _ _ _ _ _ _).run after = .ok (.Ok (mappedBytes (view p after) (slotAddress s n) 8)) after at read
  rw [stored] at read
  have effect := execute_stack_load _ _ _ read (restore_write after n (snapshot s n) fit)
  have effectExact : (executeScalar (siteAt linked si).scalar).run
      (put here .nextPC (base + BitVec.ofNat 64 (siteAt linked si).offset + BitVec.ofNat 64 (siteAt linked si).encoding.width)) =
      .ok (.Retire_Success ()) (restoreValue after n (snapshot s n)) := by
    rw [scalar, offset, width]
    change (executeScalar _).run (put here .nextPC (restorePC base n + 2#64)) = _
    rw [nextEq]
    exact effect
  have pc : here.regs.get? .PC = some (base + BitVec.ofNat 64 (siteAt linked si).offset) := by
    rw [offset]
    exact restored_pc atPC n
  have nextPC : (restoreValue after n (snapshot s n)).regs.get? .nextPC = some (restorePC base (n + 1)) :=
    (restore_other _ _ _ _ (.inr (.inl rfl))).trans (read_put _ _ _)
  have ready := post.ready _ (restored_frame (p := p) s start base n).stable (restored_mem s start base n)
  have step := retire_at ready si pc effectExact nextPC
  exact step

def restoreTrace (linked : LinkedImage) (s start : Machine) (base : Address)
    (n : Nat) (fit : n ≤ 13) : List (Machine × Site) :=
  (List.finRange n).map fun (i : Fin n) =>
    (restored s start base i,siteAt linked ⟨159 + i, by have := i.isLt; omega⟩)

theorem restore_path {p : Placement} {s start : Machine} {base : Address} (entry : SaveEntry linked p s base (link s))
    (post : RestoreEntry linked p s start base) (atPC : start.regs.get? .PC = some (restorePC base 0))
    (stackReg : start.regs.get? .x2 = some (stack s).base)
    (n : Nat) (fit : n ≤ 13) :
    BodyReplay linked base (link s) start (restoreTrace linked s start base n fit) (restored s start base n) := by
  induction n with
  | zero => exact .done _
  | succ n ih =>
    have first := ih (by omega)
    have next := restore_one entry post atPC stackReg n (by omega)
    have path := first.append next
    unfold restoreTrace at *
    rw [List.finRange_succ_last, List.map_append, List.map_map]
    exact path

end Discv5.PacketEncode.RISCV64
