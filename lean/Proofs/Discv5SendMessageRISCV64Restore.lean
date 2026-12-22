import Proofs.Discv5SendMessageRISCV64Save
import Proofs.Discv5BucketRISCV64Return

namespace Discv5.SendMessage.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM Discv5.RISCV64.LinkedFetch
open Discv5.LogDistance.RISCV64 (Machine Site Encoding link)
open Discv5.Bucket.RISCV64 (Placement view stack stackPointer savedGpr Stable Access observe Frame)
open Sail.ConcurrencyInterfaceV1.PreSail
open Discv5.NodeFind.RISCV64 (executeScalar)
open Discv5.IPLAN.RISCV64 (word_vmem_from_RAM)
open Discv5.Bucket.RISCV64 (volatile saveIndex slotAddress snapshot saved_put execute_stack_load
  advance advanceData advance_frame advance_data_frame add_immediate put_replace)

set_option maxRecDepth 10000

/-- Only the saved slots must retain their values across the callees.
The frame for the final 15 retirements starts after their last write. -/
structure RestoreEntry (p : Placement) (initial start : Machine) (base : Address) : Prop where
  ready : ∀ t, Stable p start t → t.mem = start.mem → Ready p t base (link initial)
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

theorem load_stack_word {p : Placement} {initial start s : Machine} {base : Address} (entry : RestoreEntry p initial start base)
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

def restorePC (base : Address) (n : Nat) : Address := base + BitVec.ofNat 64 (286 + 2 * n)

def restored (initial start : Machine) (base : Address) : Nat → Machine
  | 0 => start
  | n + 1 => put (restoreValue (put (restored initial start base n) .nextPC (restorePC base (n + 1))) n
      (snapshot initial n)) .PC (restorePC base (n + 1))

theorem restore_opcode (i : Nat) (fit : i < 13) :
    ∀ j : Fin 113, j.val = 98 + i →
      (siteAt j).offset = 286 + 2 * i ∧ (siteAt j).encoding.width = 2 ∧
        (siteAt j).scalar = .LOAD (BitVec.ofNat 12 (8 * i), .Regidx 2, .Regidx (saveIndex i), false, 8) := by
  intro j index
  have same : j = (⟨98 + i, by omega⟩ : Fin 113) := Fin.ext index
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

theorem restored_saved {p : Placement} {s start : Machine} {base : Address} (entry : SaveEntry p s base)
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

set_option maxHeartbeats 1500000 in
theorem restore_one {p : Placement} {s start : Machine} {base : Address}
    (entry : SaveEntry p s base) (post : RestoreEntry p s start base) (atPC : start.regs.get? .PC = some (restorePC base 0))
    (stackReg : start.regs.get? .x2 = some (stack s).base)
    (n : Nat) (fit : n < 13) :
    let si : Fin 113 := ⟨98 + n, by omega⟩
    BodyReplay base (link s) (restored s start base n)
      [observe (restorePC base n) (siteAt si) (slotAddress s n)] (restored s start base (n + 1)) := by
  intro si
  let here := restored s start base n
  let after := put here .nextPC (restorePC base (n + 1))
  obtain ⟨offset, width, scalar⟩ := restore_opcode n fit si rfl
  have nextEq : restorePC base n + 2#64 = restorePC base (n + 1) := by
    unfold restorePC
    rw [BitVec.add_assoc, show 2#64 = BitVec.ofNat 64 2 from rfl, ← BitVec.ofNat_add,
      show 286 + 2 * n + 2 = 286 + 2 * (n + 1) by omega]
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
  have ready := post.ready _ (restored_frame (p := p) s start base n).stable (restored_mem s start base n)
  have step := retire_at ready si pc effectExact nextPC
  have thisSP : stackPointer here = (stack s).base := by
    unfold stackPointer
    rw [(restored_keep s start base n .x2 (.inl rfl)).trans stackReg]
    rfl
  have touch : effectiveAddress here (siteAt si) = slotAddress s n := by
    unfold effectiveAddress
    rw [scalar]
    change stackPointer here + (BitVec.ofNat 12 (8 * n)).signExtend 64 = _
    rw [thisSP, addressAt]
  change effectiveAddress (restored s start base n) (siteAt si) = slotAddress s n at touch
  simpa only [observed, touch, sitePC, restorePC, offset, restored] using step

def restoreTrace (s : Machine) (base : Address) (n : Nat) (fit : n ≤ 13) : List Access :=
  (List.finRange n).map fun (i : Fin n) =>
    observe (restorePC base i) (siteAt ⟨98 + i, by have := i.isLt; omega⟩) (slotAddress s i)

theorem restore_path {p : Placement} {s start : Machine} {base : Address} (entry : SaveEntry p s base)
    (post : RestoreEntry p s start base) (atPC : start.regs.get? .PC = some (restorePC base 0))
    (stackReg : start.regs.get? .x2 = some (stack s).base)
    (n : Nat) (fit : n ≤ 13) :
    BodyReplay base (link s) start (restoreTrace s base n fit) (restored s start base n) := by
  induction n with
  | zero => exact .done _
  | succ n ih =>
    have first := ih (by omega)
    have next := restore_one entry post atPC stackReg n (by omega)
    have path := first.append next
    unfold restoreTrace at *
    rw [List.finRange_succ_last, List.map_append, List.map_map]
    exact path

private theorem deallocate {p : Placement} {initial s : Machine} {base : Address}
    (ready : Ready p s base (link initial))
    (atPC : s.regs.get? .PC = some (base + 312#64)) (sp : s.regs.get? .x2 = some (stack initial).base) :
    BodyReplay base (link initial) s [observe (base + 312#64) (siteAt 111) 0]
      (advanceData s (base + 314#64) .x2 (stackPointer initial)) := by
  let next := put s .nextPC (base + 314#64)
  have read : (rX_bits (.Regidx 2)).run next = .ok (stack initial).base next := by
    have sr : next.regs.get? .x2 = some (stack initial).base := (read_put_other _ _ _ _ (by decide)).trans sp
    simp [rX_bits, rX, Sail.BitVec.toNatInt, regval_from_reg, run_read next .x2 _ sr]
  have total : (stack initial).base + 112#64 = stackPointer initial := by
    change stackPointer initial - 112#64 + 112#64 = stackPointer initial
    exact BitVec.sub_add_cancel _ _
  have updated : (wX_bits (.Regidx 2) ((stack initial).base + (112 : BitVec 12).signExtend 64)).run next =
      .ok () (put next .x2 (stackPointer initial)) := by
    erw [show (112 : BitVec 12).signExtend 64 = 112#64 from rfl, total]
    rfl
  have effect : (executeScalar (siteAt 111).scalar).run
      (put s .nextPC (base + BitVec.ofNat 64 (siteAt 111).offset + BitVec.ofNat 64 (siteAt 111).encoding.width)) =
      .ok (.Retire_Success ()) (put next .x2 (stackPointer initial)) := by
    change (executeScalar (.ITYPE (112, .Regidx 2, .Regidx 2, .ADDI))).run (put s .nextPC (base + 312#64 + 2#64)) = _
    have fall : base + 312#64 + 2#64 = base + 314#64 := by rw [BitVec.add_assoc]; rfl
    rw [fall]
    exact add_immediate 112 (.Regidx 2) (.Regidx 2) (stack initial).base read updated
  exact retire_at ready 111 atPC effect
    ((read_put_other _ _ _ _ (by decide)).trans (read_put _ _ _))

private theorem return_link {p : Placement} {initial start s : Machine} {base : Address}
    (post : RestoreEntry p initial start base) (frame : Frame p start s) (mem : s.mem = start.mem)
    (atPC : s.regs.get? .PC = some (base + 314#64)) (ra : s.regs.get? .x1 = some (link initial)) :
    BodyReplay base (link initial) s [observe (base + 314#64) (siteAt 112) 0] (advance s (link initial)) := by
  let next := put s .nextPC (base + 316#64)
  have nextFrame := frame.put .nextPC (base + 316#64) rfl
  have profile := post.ready next nextFrame.stable mem
  have aligned := halfword_aligned_of_toNat _ post.linkAligned
  have native := run_link_return next (link initial) (base + 316#64)
    ((read_put_other _ _ _ _ (by decide)).trans ra) (read_put _ _ _) aligned profile.compressed profile.landingPads
  have effect : (executeScalar (siteAt 112).scalar).run
      (put s .nextPC (base + BitVec.ofNat 64 (siteAt 112).offset + BitVec.ofNat 64 (siteAt 112).encoding.width)) =
      .ok (.Retire_Success ()) (put s .nextPC (link initial)) := by
    change (execute_JALR 0 (.Regidx 1) (.Regidx 0)).run (put s .nextPC (base + 314#64 + 2#64)) = _
    have fall : base + 314#64 + 2#64 = base + 316#64 := by rw [BitVec.add_assoc]; rfl
    rw [fall]
    simpa only [next, put_replace] using native
  exact retire_at (post.ready s frame.stable mem) 112 atPC effect (read_put _ _ _)

def exitTrace (s : Machine) (base : Address) : List Access :=
  restoreTrace s base 13 (by decide) ++
    [observe (base + 312#64) (siteAt 111) 0, observe (base + 314#64) (siteAt 112) 0]

private theorem finish_restored {p : Placement} {initial s spill : Machine} {base : Address}
    (entry : SaveEntry p initial base) (post : RestoreEntry p initial s base)
    (native : BodyReplay base (link initial) s (restoreTrace initial base 13 (by decide)) spill)
    (frameRestored : Frame p s spill) (eq : spill.mem = s.mem)
    (here : spill.regs.get? .PC = some (base + 312#64))
    (stackRestored : spill.regs.get? .x2 = some (stack initial).base)
    (regs : ∀ i < 13, savedGpr spill i = savedGpr initial i)
    (value : spill.regs.get? .x10 = s.regs.get? .x10) :
    ∃ t, t = advance (advanceData spill (base+314#64) .x2 (stackPointer initial)) (link initial) ∧
      BodyReplay base (link initial) s (exitTrace initial base) t ∧ Frame p s t ∧ t.mem = s.mem ∧
      t.regs.get? .PC = some (link initial) ∧ t.regs.get? .x10 = s.regs.get? .x10 ∧
      t.regs.get? .x2 = initial.regs.get? .x2 ∧ (∀ i < 13, savedGpr t i = savedGpr initial i) := by
  let popped := advanceData spill (base + 314#64) .x2 (stackPointer initial)
  let final := advance popped (link initial)
  have release := deallocate (post.ready _ frameRestored.stable eq) here stackRestored
  have framePopped : Frame p s popped := advance_data_frame frameRestored _ .x2 _ rfl
  have saved (i : Nat) (fit : i < 13) : savedGpr popped i = savedGpr initial i := by
    unfold popped advanceData
    rw [saved_put .PC _ _ (.inl rfl), saved_put .x2 _ _ (.inr (.inr rfl)),
      saved_put .nextPC _ _ (.inr (.inl rfl))]
    exact regs i fit
  have ra : popped.regs.get? .x1 = some (link initial) := (saved 0 (by decide)).trans post.linkReg
  have last := return_link post framePopped eq (read_put _ _ _) ra
  refine ⟨final, rfl, ?_, advance_frame framePopped _, eq, read_put _ _ _, ?_, ?_, ?_⟩
  · simpa only [exitTrace, List.append_assoc, List.singleton_append] using (native.append release).append last
  · unfold final popped advance advanceData
    rw [read_put_other _ _ _ _ (by decide), read_put_other _ _ _ _ (by decide),
      read_put_other _ _ _ _ (by decide), read_put_other _ _ _ _ (by decide),
      read_put_other _ _ _ _ (by decide)]
    exact value
  · unfold final popped advance advanceData
    rw [read_put_other _ _ _ _ (by decide), read_put_other _ _ _ _ (by decide),
      read_put_other _ _ _ _ (by decide), read_put, entry.stackReg]
  · intro i fit
    unfold final advance
    rw [saved_put .PC _ _ (.inl rfl), saved_put .nextPC _ _ (.inr (.inl rfl))]
    exact saved i fit

theorem finish {p : Placement} {initial s : Machine} {base : Address}
    (entry : SaveEntry p initial base) (post : RestoreEntry p initial s base)
    (pc : s.regs.get? .PC = some (base + 286#64)) (sp : s.regs.get? .x2 = some (stack initial).base) :
    ∃ t, t = advance (advanceData (restored initial s base 13) (base+314#64) .x2
      (stackPointer initial)) (link initial) ∧
      BodyReplay base (link initial) s (exitTrace initial base) t ∧ Frame p s t ∧ t.mem = s.mem ∧
      t.regs.get? .PC = some (link initial) ∧ t.regs.get? .x10 = s.regs.get? .x10 ∧
      t.regs.get? .x2 = initial.regs.get? .x2 ∧ (∀ i < 13, savedGpr t i = savedGpr initial i) := by
  exact finish_restored (spill := restored initial s base 13) entry post
    (restore_path entry post pc sp 13 (by decide))
    (restored_frame initial s base 13) (restored_mem initial s base 13)
    (restored_pc pc 13) ((restored_keep initial s base 13 .x2 (.inl rfl)).trans sp)
    (fun i fit => restored_saved (start := s) entry 13 i (by decide) fit)
    (restored_keep initial s base 13 .x10 (.inr rfl))

end Discv5.SendMessage.RISCV64
