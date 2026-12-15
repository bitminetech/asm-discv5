import Proofs.Discv5RLPHeaderRISCV64Execute

set_option linter.unusedSimpArgs false

namespace Discv5.RLPHeader.RISCV64

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1 Discv5.Baseline Discv5.RISCV64.LinuxRAM
open Discv5.StoreBE.RISCV64 (Placement patchRAM virtualMemory)
open Discv5.StoreBE (bitCount)

theorem Retires.trans {layout : Placement} {base : Address} {a b c : Machine} {xs ys : List Access}
    (first : Retires layout base a xs b) (second : Retires layout base b ys c) :
    Retires layout base a (xs ++ ys) c := by
  induction first with
  | done => exact second
  | next site inImage pc fetched decoded retired kept memory tail ih =>
    exact .next site inImage pc fetched decoded retired kept memory (ih second)

theorem Retires.keeps {layout : Placement} {base : Address} {a b : Machine} {xs : List Access}
    (run : Retires layout base a xs b) : Kept a b := by
  induction run with
  | done => exact .refl _
  | next _ _ _ _ _ _ kept _ _ ih => exact kept.trans ih

structure Context (layout : Placement) (base : Address) (initial before : Machine) : Prop where
  kept : Kept initial before
  machine : RAMFrame layout.ordinary initial before
  code : CodeLoaded layout base before

theorem Context.refl {layout : Placement} {base : Address} {s : Machine} (entry : Entry layout s base) :
    Context layout base s s := ⟨Kept.refl _, RAMFrame.refl _ _, entry.loaded⟩

private theorem Context.keep {layout : Placement} {base : Address} {initial a b : Machine}
    (ctx : Context layout base initial a) (known : Kept a b) (mem : b.mem = a.mem) :
    Context layout base initial b :=
  ⟨ctx.kept.trans known, ctx.machine.trans (RAMFrame.same mem), by unfold CodeLoaded virtualMemory at *; rw [mem]; exact ctx.code⟩

private def advance (s : Machine) (next : Address) (r : Register) (value : RegisterType r) : Machine :=
  put (put (put s .nextPC next) r value) .PC next

private theorem advance_frame (s : Machine) (next : Address) (r : Register) (value : RegisterType r)
    (allowed : WritableRegister r = true) : Kept s (advance s next r value) :=
  (update_keeps s .nextPC next rfl).trans
    ((update_keeps _ r value allowed).trans (update_keeps _ .PC next rfl))

private theorem advance_pc (s : Machine) (next : Address) (r : Register) (value : RegisterType r) :
    (advance s next r value).regs.get? .PC = some next := read_put _ _ _

private theorem advance_written (s : Machine) (next : Address) (r : Register) (value : RegisterType r)
    (notPC : r ≠ .PC) : (advance s next r value).regs.get? r = some value := by
  unfold advance
  rw [read_put_other _ _ _ _ notPC, read_put]

private theorem advance_other (s : Machine) (next : Address) (r q : Register) (value : RegisterType r)
    (notPC : q ≠ .PC) (notNext : q ≠ .nextPC) (other : q ≠ r) :
    (advance s next r value).regs.get? q = s.regs.get? q := by
  unfold advance
  rw [read_put_other _ _ _ _ notPC, read_put_other _ _ _ _ other, read_put_other _ _ _ _ notNext]

private def branched (s : Machine) (fall target : Address) (take : Bool) : Machine :=
  if take then put (put (put s .nextPC fall) .nextPC target) .PC target
  else put (put s .nextPC fall) .PC fall

private theorem branch_frame (s : Machine) (fall target : Address) (take : Bool) :
    Kept s (branched s fall target take) := by
  cases take
  · exact (update_keeps s .nextPC fall rfl).trans (update_keeps _ .PC fall rfl)
  · exact (update_keeps s .nextPC fall rfl).trans
      ((update_keeps _ .nextPC target rfl).trans (update_keeps _ .PC target rfl))

private theorem branch_pc (s : Machine) (fall target : Address) (take : Bool) :
    (branched s fall target take).regs.get? .PC = some (if take then target else fall) := by
  cases take <;> exact read_put _ _ _

private theorem branch_other (s : Machine) (fall target : Address) (take : Bool) (q : Register)
    (notPC : q ≠ .PC) (notNext : q ≠ .nextPC) :
    (branched s fall target take).regs.get? q = s.regs.get? q := by
  cases take <;> simp [branched, read_put_other, notPC, notNext]

private theorem record {layout : Placement} {initial before after : Machine} {base : Address}
    (entry : Entry layout initial base) (ctx : Context layout base initial before)
    (index : Fin 22) (pc : before.regs.get? .PC = some (base + BitVec.ofNat 64 (siteAt index).offset))
    {access : Access} (obs : observe (base + BitVec.ofNat 64 (siteAt index).offset) (siteAt index)
        (pointer before) (storeValue before (siteAt index)) = access)
    (retired : (retireDecoded (siteAt index).encoding.width (siteAt index).instr).run before =
      .ok true after) (kept : Kept before after)
    (memory : after.mem = (applyWrite layout before access).mem) :
    Retires layout base before [access] after := by
  have member := site_member index
  obtain ⟨compressed, pads⟩ := entry.platform.profile before ctx.kept
  rw [← obs] at memory ⊢
  exact .next _ member pc (actual_fetch entry member ctx.kept ctx.machine ctx.code pc)
    (decoded_with_extensions before compressed pads member) retired kept memory (.done _)

private theorem linear {layout : Placement} {initial s : Machine} {base : Address}
    (entry : Entry layout initial base) (ctx : Context layout base initial s)
    (index : Fin 22) (pc next : Address) (r : Register) (value : RegisterType r)
    (allowed : WritableRegister r = true) (notNext : .nextPC ≠ r)
    (atPC : s.regs.get? .PC = some pc) (sitePC : pc = base + BitVec.ofNat 64 (siteAt index).offset)
    (increment : pc + BitVec.ofNat 64 (siteAt index).encoding.width = next)
    (known : observe pc (siteAt index) (pointer s) (storeValue s (siteAt index)) =
      observe pc (siteAt index) 0 0)
    (noOutput : (observe pc (siteAt index) 0 0).write = none)
    (execute : (executeScalar (siteAt index).scalar).run (put s .nextPC next) =
      .ok (.Retire_Success ()) (put (put s .nextPC next) r value)) :
    Retires layout base s [event base index] (advance s next r value) := by
  have one : (retireDecoded (siteAt index).encoding.width (siteAt index).instr).run s =
      .ok true (advance s next r value) :=
    retire_site (site_member index) pc next atPC (increment ▸ execute)
      ((read_put_other _ _ _ _ notNext).trans (read_put _ _ _))
  refine record entry ctx index (sitePC ▸ atPC) ?_ one (advance_frame s next r value allowed) ?_
  · simpa only [event, ← sitePC] using known
  · unfold event applyWrite
    rw [← sitePC, noOutput]
    rfl

private theorem branch_step {layout : Placement} {initial s : Machine} {base : Address}
    (entry : Entry layout initial base) (ctx : Context layout base initial s)
    (index : Fin 22) (pc fall target : Address) (take : Bool)
    (atPC : s.regs.get? .PC = some pc) (sitePC : pc = base + BitVec.ofNat 64 (siteAt index).offset)
    (increment : pc + BitVec.ofNat 64 (siteAt index).encoding.width = fall)
    (obs : observe pc (siteAt index) (pointer s) (storeValue s (siteAt index)) = observe pc (siteAt index) 0 0)
    (noOutput : (observe pc (siteAt index) 0 0).write = none)
    (execute : (executeScalar (siteAt index).scalar).run (put s .nextPC fall) =
      .ok (.Retire_Success ()) (if take then put (put s .nextPC fall) .nextPC target else put s .nextPC fall)) :
    Retires layout base s [event base index] (branched s fall target take) := by
  have one : (retireDecoded (siteAt index).encoding.width (siteAt index).instr).run s =
      .ok true (branched s fall target take) := by
    cases take with
    | false => exact retire_site (site_member index) pc fall atPC (increment ▸ execute) (read_put _ _ _)
    | true => exact retire_site (site_member index) pc target atPC (increment ▸ execute) (read_put _ _ _)
  refine record entry ctx index (sitePC ▸ atPC) ?_ one (branch_frame s fall target take) ?_
  · simpa only [event, ← sitePC] using obs
  · unfold event applyWrite
    rw [← sitePC, noOutput]
    cases take <;> rfl

private theorem add_offset (base : Address) (a b : Nat) :
    base + BitVec.ofNat 64 a + BitVec.ofNat 64 b = base + BitVec.ofNat 64 (a + b) := by
  rw [BitVec.add_assoc, BitVec.ofNat_add]

private theorem insn_target {layout : Placement} {initial : Machine} {base : Address}
    (entry : Entry layout initial base) (off : Nat) (small : off < 68) (even : off % 2 = 0) :
    Sail.BitVec.access (base + BitVec.ofNat 64 off) 0 = 0#1 := by
  have bound := entry.codeExtent
  change base.toNat + 68 ≤ 2^64 at bound
  apply halfword_aligned_of_toNat
  rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : off < 2^64),
    Nat.mod_eq_of_lt (by omega : base.toNat + off < 2^64)]
  have aligned := entry.codeAligned
  omega




private theorem advance_context {layout : Placement} {base : Address} {initial s : Machine}
    (ctx : Context layout base initial s) (next : Address) (r : Register) (value : RegisterType r)
    (allowed : WritableRegister r = true) :
    Context layout base initial (advance s next r value) :=
  ctx.keep (advance_frame s next r value allowed) rfl

private theorem branch_context {layout : Placement} {base : Address} {initial s : Machine}
    (ctx : Context layout base initial s) (fall target : Address) (take : Bool) :
    Context layout base initial (branched s fall target take) :=
  ctx.keep (branch_frame s fall target take) (by cases take <;> rfl)

private theorem in_region {r : Region} (fit : r.Valid) (i : Nat) (inside : i < r.size) :
    r.Contains (r.base + BitVec.ofNat 64 i) := by
  change r.base.toNat + r.size ≤ 2^64 at fit
  simp only [Region.Contains, BitVec.toNat_add, BitVec.toNat_ofNat]
  rw [Nat.mod_eq_of_lt (show i < 2^64 by omega),
    Nat.mod_eq_of_lt (show r.base.toNat + i < 2^64 by omega)]
  omega

private def storePost (layout : Placement) (s : Machine) (pc addr : Address) (byte : BitVec 8) : Machine :=
  put (patchRAM (put s .nextPC pc) (layout.physical addr) byte) .PC pc

private theorem storeOther (layout : Placement) (s : Machine) (pc addr : Address) (byte : BitVec 8)
    (r : Register) (notPC : r ≠ .PC) (notNext : r ≠ .nextPC) :
    (storePost layout s pc addr byte).regs.get? r = s.regs.get? r := by
  unfold storePost
  rw [read_put_other _ _ _ _ notPC]
  exact read_put_other _ _ _ _ notNext

private theorem store_pc (layout : Placement) (s : Machine) (pc addr : Address) (byte : BitVec 8) :
    (storePost layout s pc addr byte).regs.get? .PC = some pc := read_put _ _ _

private theorem store_context {layout : Placement} {base : Address} {initial s : Machine}
    (entry : Entry layout initial base) (ctx : Context layout base initial s) (pc addr : Address)
    (byte : BitVec 8) (inside : (output initial).Contains addr) :
    Context layout base initial (storePost layout s pc addr byte) := by
  have ordinary := entry.platform.outputOrdinary _ inside
  let before := put s .nextPC pc
  let patch := patchRAM before (layout.physical addr) byte
  let after := storePost layout s pc addr byte
  have preserve := ctx.kept.trans
    ((update_keeps s .nextPC pc rfl).trans ((patch_keeps before _ byte).trans (update_keeps patch .PC pc rfl)))
  have ram : RAMFrame layout.ordinary s after :=
    RAMFrame.insert (s := s) ordinary byte
  refine ⟨preserve, ctx.machine.trans ram, ?_⟩
  intro i hi
  have small : i < 68 := by have len : Image.riscv64Bytes.length = 66 := rfl; omega
  have here := in_region (r := textRegion base) entry.codeExtent i small
  have diff := entry.platform.disjoint _ _ here inside
  have diffNat : (layout.physical (base + BitVec.ofNat 64 i)).toNat ≠ (layout.physical addr).toNat :=
    fun h => diff (BitVec.eq_of_toNat_eq h)
  have same := ctx.code i hi
  unfold virtualMemory at same
  change ((s.mem.insert (layout.physical addr).toNat byte)[(layout.physical
    (base + BitVec.ofNat 64 i)).toNat]?).getD 0#8 = _
  rw [Std.ExtHashMap.getElem?_insert]
  simpa [diffNat, Ne.symm diffNat] using same

private theorem store_step {layout : Placement} {base : Address} {initial s : Machine}
    (entry : Entry layout initial base) (ctx : Context layout base initial s)
    (index : Fin 22) (pc next addr : Address) (value : BitVec 8)
    (atPC : s.regs.get? .PC = some pc) (sitePC : pc = base + BitVec.ofNat 64 (siteAt index).offset)
    (increment : pc + BitVec.ofNat 64 (siteAt index).encoding.width = next)
    (ptr : pointer s = addr) (byte : storeValue s (siteAt index) = value)
    (observation : (observe pc (siteAt index) addr value).write = some (addr, value))
    (exec : (executeScalar (siteAt index).scalar).run (put s .nextPC next) =
      .ok (.Retire_Success ()) (patchRAM (put s .nextPC next) (layout.physical addr) value)) :
    Retires layout base s [event base index addr value] (storePost layout s next addr value) := by
  have one : (retireDecoded (siteAt index).encoding.width (siteAt index).instr).run s =
      .ok true (storePost layout s next addr value) :=
    retire_site (site_member index) pc next atPC (increment ▸ exec) (read_put _ _ _)
  refine record entry ctx index (sitePC ▸ atPC) ?_ one ?_ ?_
  · simp only [event, ptr, byte]
  · exact (update_keeps s .nextPC next rfl).trans
      ((patch_keeps _ _ value).trans (update_keeps _ .PC next rfl))
  · unfold applyWrite event
    rw [← sitePC, observation]
    rfl

namespace Scheduled

/-- A memory edit preserves the header's executable context and commutes
    with each store in its exclusive output range. -/
structure Edit (p : Placement) (base : Address) (initial : Machine) where
  update : Std.ExtHashMap Nat (BitVec 8) → Std.ExtHashMap Nat (BitVec 8)
  stable : ∀ s, Context p base initial s → Context p base initial {s with mem := update s.mem}
  commute : ∀ m addr byte, (output initial).Contains addr →
    update (m.insert (p.physical addr).toNat byte) = (update m).insert (p.physical addr).toNat byte

def Edit.atState {p : Placement} {base : Address} {initial : Machine}
    (d : Edit p base initial) (s : Machine) : Machine := {s with mem := d.update s.mem}

/-- A caller with a complete register file can still read every slot after the call. -/
def PreservesSlots (s t : Machine) : Prop :=
  ∀ r, (s.regs.get? r).isSome = true → (t.regs.get? r).isSome = true

theorem PreservesSlots.trans {s t u : Machine}
    (a : PreservesSlots s t) (b : PreservesSlots t u) : PreservesSlots s u :=
  fun r live => b r (a r live)

private theorem put_slots (s : Machine) (r : Register) (x : RegisterType r) :
    PreservesSlots s (put s r x) := by
  intro q h
  by_cases eq : q = r
  · subst q
    rw [read_put]
    rfl
  · rw [read_put_other _ _ _ _ eq]
    exact h

inductive Spine (p : Placement) (base : Address) (initial : Machine) :
    Machine → List Access → Machine → Prop where
  | done (s) : Spine p base initial s [] s
  | one {s t ev} (slots : PreservesSlots s t) (step : ∀ d : Edit p base initial,
      Retires p base (d.atState s) [ev] (d.atState t)) : Spine p base initial s [ev] t
  | trans {s t u a b} (first : Spine p base initial s a t)
      (second : Spine p base initial t b u) : Spine p base initial s (a ++ b) u

theorem Spine.serial {p : Placement} {base : Address} {initial s t : Machine} {events : List Access}
    (h : Spine p base initial s events t) : Retires p base s events t := by
  induction h with
  | done => exact .done _
  | one _ step => exact step ⟨id, fun _ h => h, fun _ _ _ _ => rfl⟩
  | trans _ _ a b => exact a.trans b

theorem Spine.slots {p : Placement} {base : Address} {initial s t : Machine} {events : List Access}
    (h : Spine p base initial s events t) : PreservesSlots s t := by
  induction h with
  | done => exact fun _ h => h
  | one slots _ => exact slots
  | trans _ _ a b => exact a.trans b

private theorem uniform_linear {layout : Placement} {initial s : Machine} {base : Address}
    (entry : Entry layout initial base) (ctx : Context layout base initial s)
    (index : Fin 22) (pc next : Address) (r : Register) (value : RegisterType r)
    (allowed : WritableRegister r = true) (notNext : .nextPC ≠ r)
    (atPC : s.regs.get? .PC = some pc) (sitePC : pc = base + BitVec.ofNat 64 (siteAt index).offset)
    (increment : pc + BitVec.ofNat 64 (siteAt index).encoding.width = next)
    (known : observe pc (siteAt index) (pointer s) (storeValue s (siteAt index)) =
      observe pc (siteAt index) 0 0)
    (noOutput : (observe pc (siteAt index) 0 0).write = none)
    (execute : ∀ d : Edit layout base initial, (executeScalar (siteAt index).scalar).run (put (d.atState s) .nextPC next) =
      .ok (.Retire_Success ()) (put (put (d.atState s) .nextPC next) r value)) :
    Spine layout base initial s [event base index] (advance s next r value) := by
  apply Spine.one
  · exact ((put_slots _ _ _).trans (put_slots _ _ _)).trans (put_slots _ _ _)
  intro d
  exact linear entry (d.stable _ ctx) index pc next r value allowed notNext atPC sitePC
    increment known noOutput (execute d)

private theorem uniform_branch_step {layout : Placement} {initial s : Machine} {base : Address}
    (entry : Entry layout initial base) (ctx : Context layout base initial s)
    (index : Fin 22) (pc fall target : Address) (take : Bool)
    (atPC : s.regs.get? .PC = some pc) (sitePC : pc = base + BitVec.ofNat 64 (siteAt index).offset)
    (increment : pc + BitVec.ofNat 64 (siteAt index).encoding.width = fall)
    (obs : observe pc (siteAt index) (pointer s) (storeValue s (siteAt index)) = observe pc (siteAt index) 0 0)
    (noOutput : (observe pc (siteAt index) 0 0).write = none)
    (execute : ∀ d : Edit layout base initial, (executeScalar (siteAt index).scalar).run (put (d.atState s) .nextPC fall) =
      .ok (.Retire_Success ()) (if take then put (put (d.atState s) .nextPC fall) .nextPC target else put (d.atState s) .nextPC fall)) :
    Spine layout base initial s [event base index] (branched s fall target take) := by
  apply Spine.one
  · cases take
    · exact (put_slots _ _ _).trans (put_slots _ _ _)
    · exact ((put_slots _ _ _).trans (put_slots _ _ _)).trans (put_slots _ _ _)
  intro d
  have eq : d.atState (branched s fall target take) = branched (d.atState s) fall target take := by
    cases take <;> rfl
  rw [eq]
  exact branch_step entry (d.stable _ ctx) index pc fall target take atPC sitePC
    increment obs noOutput (execute d)

private theorem uniform_store_step {layout : Placement} {base : Address} {initial s : Machine}
    (entry : Entry layout initial base) (ctx : Context layout base initial s)
    (index : Fin 22) (pc next addr : Address) (value : BitVec 8)
    (atPC : s.regs.get? .PC = some pc) (sitePC : pc = base + BitVec.ofNat 64 (siteAt index).offset)
    (increment : pc + BitVec.ofNat 64 (siteAt index).encoding.width = next)
    (ptr : pointer s = addr) (byte : storeValue s (siteAt index) = value)
    (observation : (observe pc (siteAt index) addr value).write = some (addr, value))
    (inside : (output initial).Contains addr)
    (exec : ∀ d : Edit layout base initial, (executeScalar (siteAt index).scalar).run (put (d.atState s) .nextPC next) =
      .ok (.Retire_Success ()) (patchRAM (put (d.atState s) .nextPC next) (layout.physical addr) value)) :
    Spine layout base initial s [event base index addr value] (storePost layout s next addr value) := by
  apply Spine.one
  · exact (put_slots s .nextPC next).trans (put_slots _ .PC next)
  intro d
  have eq : d.atState (storePost layout s next addr value) =
      storePost layout (d.atState s) next addr value := by
    unfold Edit.atState storePost put patchRAM
    simp only [d.commute _ _ _ inside]
  rw [eq]
  exact store_step entry (d.stable _ ctx) index pc next addr value atPC sitePC
    increment ptr byte observation (exec d)

private theorem return_at {layout : Placement} {initial s : Machine} {base : Address}
    (entry : Entry layout initial base) (ctx : Context layout base initial s)
    (index : Fin 22) (atIndex : index = 5 ∨ index = 21)
    (pc : s.regs.get? .PC = some (base + BitVec.ofNat 64 (siteAt index).offset)) :
    ∃ t, Spine layout base initial s [event base index] t ∧ t.regs.get? .PC = some (link initial) ∧
      t.regs.get? .x10 = s.regs.get? .x10 := by
  let address := base + BitVec.ofNat 64 (siteAt index).offset
  let fall := address + BitVec.ofNat 64 (siteAt index).encoding.width
  let dest := link initial
  let before := put s .nextPC fall
  let t := branched s fall dest true
  have live := ctx.kept.trans (update_keeps s .nextPC fall rfl)
  have linkReg : before.regs.get? .x1 = some dest :=
    (live.protectedRegisters .x1 rfl).trans entry.linkValue
  have aligned := halfword_aligned_of_toNat dest entry.linkAligned
  have instruction : (siteAt index).scalar = .JALR (0, .Regidx 1, .Regidx 0) := by
    rcases atIndex with rfl | rfl <;> rfl
  have obs : observe address (siteAt index) (pointer s) (storeValue s (siteAt index)) =
      observe address (siteAt index) 0 0 := by rcases atIndex with rfl | rfl <;> rfl
  have noWrite : (observe address (siteAt index) 0 0).write = none := by
    rcases atIndex with rfl | rfl <;> rfl
  have run : Spine layout base initial s [event base index] t := by
    apply uniform_branch_step entry ctx index address fall dest true pc rfl rfl obs noWrite
    rw [instruction]
    intro d
    obtain ⟨compressed, pads⟩ := entry.platform.profile (d.atState before) ⟨live.protectedRegisters, live.tags, live.effects, live.counter, live.choice⟩
    exact run_link_return (d.atState before) dest fall linkReg (read_put _ _ _) aligned compressed pads
  exact ⟨t, run, branch_pc _ _ _ _, branch_other _ _ _ _ _ (by decide) (by decide)⟩


private theorem compare_branch {layout : Placement} {s : Machine} {base : Address}
    (entry : Entry layout s base) :
    ∃ t, Spine layout base s s [event base 0, event base 1] t ∧ Context layout base s t ∧
      t.regs.get? .PC = some (if (inputValue s).toNat ≤ 55 then base + 8#64 else base + 18#64) ∧
      t.regs.get? .x10 = some (pointer s) ∧ t.regs.get? .x12 = some (tag s) := by
  let u := advance s (base + 4#64) .x5 55#64
  have initial : Context layout base s s := Context.refl entry
  have ctx := advance_context initial (base + 4#64) .x5 55#64 rfl
  have e0 : Spine layout base s s [event base 0] u := by
    apply uniform_linear entry initial 0 base (base + 4#64) .x5 55#64 rfl (by decide) entry.pc
      (BitVec.add_zero _).symm rfl rfl rfl
    intro d
    exact limit _
  let take := decide (55 < (inputValue s).toNat)
  let t := branched u (base + 8#64) (base + 18#64) take
  have e1 : Spine layout base s u [event base 1] t := by
    let step := put u .nextPC (base + 8#64)
    have context := ctx.keep (update_keeps u .nextPC (base + 8#64) rfl) rfl
    have r5 : step.regs.get? .x5 = some 55#64 :=
      (read_put_other _ _ _ _ (by decide)).trans (advance_written _ _ _ _ (by decide))
    have r11 : step.regs.get? .x11 = some (inputValue s) :=
      (context.kept.protectedRegisters .x11 rfl).trans entry.lengthValue
    have atPC : step.regs.get? .PC = some (base + 4#64) :=
      (read_put_other _ _ _ _ (by decide)).trans (advance_pc _ _ _ _)
    have aligned : Sail.BitVec.access (base + 4#64 + sign_extend (m := 64) (14 : BitVec 13)) 0 = 0#1 := by
      rw [show sign_extend (m := 64) (14 : BitVec 13) = 14#64 from rfl, add_offset base 4 14]
      exact insn_target entry 18 (by decide) (by decide)
    apply uniform_branch_step entry ctx 1 (base + 4#64) (base + 8#64) (base + 18#64) take
      (advance_pc _ _ _ _) rfl (add_offset base 4 4) rfl rfl
    intro d
    have c := (entry.platform.profile (d.atState step) ⟨context.kept.protectedRegisters, context.kept.tags, context.kept.effects, context.kept.counter, context.kept.choice⟩).1
    have exec := branch_shortness (d.atState step) (base + 4#64) 55#64 (inputValue s) 14 atPC r5 r11 aligned c
    rw [show sign_extend (m := 64) (14 : BitVec 13) = 14#64 from rfl, add_offset base 4 14] at exec
    simpa [take] using exec
  refine ⟨t, e0.trans e1, branch_context ctx _ _ _, ?_, ?_, ?_⟩
  · have h := branch_pc u (base + 8#64) (base + 18#64) take
    by_cases small : (inputValue s).toNat ≤ 55
    · simpa [take, t, small, Nat.not_lt.mpr small] using h
    · simpa [take, t, small, Nat.lt_of_not_ge small] using h
  · exact (branch_other _ _ _ _ _ (by decide) (by decide)).trans
      ((advance_other _ _ _ _ _ (by decide) (by decide) (by decide)).trans entry.pointerValue)
  · exact (branch_other _ _ _ _ _ (by decide) (by decide)).trans
      ((advance_other _ _ _ _ _ (by decide) (by decide) (by decide)).trans entry.tagValue)

private theorem short_prefix {n k : BitVec 64} (small : n.toNat ≤ 55) :
    (k + n).truncate 8 = prefixByte n k := by
  unfold prefixByte
  rw [if_pos small, BitVec.truncate_eq_setWidth, BitVec.setWidth_add _ _ (by decide), BitVec.ofNat_add]
  rfl

private theorem short {layout : Placement} {initial s : Machine} {base : Address}
    (entry : Entry layout initial base) (ctx : Context layout base initial s)
    (pc : s.regs.get? .PC = some (base + 8#64))
    (ptr : s.regs.get? .x10 = some (pointer initial)) (tagReg : s.regs.get? .x12 = some (tag initial))
    (small : (inputValue initial).toNat ≤ 55) :
    ∃ t, Spine layout base initial s [event base 2, event base 3 (pointer initial) (prefixByte (inputValue initial) (tag initial)),
      event base 4, event base 5] t ∧ t.regs.get? .PC = some (link initial) ∧
      t.regs.get? .x10 = some (pointer initial + 1#64) := by
  let addr := pointer initial
  let len := inputValue initial
  let value := tag initial + len
  let byte := prefixByte len (tag initial)
  let s1 := advance s (base + 10#64) .x12 value
  have ctx1 := advance_context ctx (base + 10#64) .x12 value rfl
  have e1 : Spine layout base initial s [event base 2] s1 := by
    let u := put s .nextPC (base + 10#64)
    have x12 : u.regs.get? .x12 = some (tag initial) := (read_put_other _ _ _ _ (by decide)).trans tagReg
    have x11 : u.regs.get? .x11 = some len :=
      ((ctx.kept.trans (update_keeps s .nextPC (base + 10#64) rfl)).protectedRegisters .x11 rfl).trans entry.lengthValue
    apply uniform_linear entry ctx 2 (base + 8#64) (base + 10#64) .x12 value rfl (by decide)
      pc rfl (add_offset base 8 2) rfl rfl
    intro d
    exact short_tag (d.atState u) _ _ x12 x11
  let s2 := storePost layout s1 (base + 14#64) addr byte
  have atAddr : (output initial).Contains addr := by
    have h := in_region (r := output initial) entry.outputExtent 0 (by change 0 < (result initial).length; simp [result, reference])
    simpa [addr, output] using h
  have ctx2 := store_context entry ctx1 (base + 14#64) addr byte atAddr
  have ptr1 : s1.regs.get? .x10 = some addr :=
    (advance_other _ _ _ _ _ (by decide) (by decide) (by decide)).trans ptr
  have e2 : Spine layout base initial s1 [event base 3 addr byte] s2 := by
    let u := put s1 .nextPC (base + 14#64)
    have now := ctx1.keep (update_keeps s1 .nextPC (base + 14#64) rfl) rfl
    have x12 : u.regs.get? .x12 = some value :=
      (read_put_other _ _ _ _ (by decide)).trans (advance_written _ _ _ _ (by decide))
    have ptrEq : pointer s1 = addr := by change (s1.regs.get? .x10).getD 0 = _; rw [ptr1]; rfl
    have byteEq : storeValue s1 (siteAt 3) = byte := by
      change ((s1.regs.get? .x12).getD 0).truncate 8 = _
      rw [advance_written _ _ _ _ (by decide)]
      exact short_prefix small
    apply uniform_store_step entry ctx1 3 (base + 10#64) (base + 14#64) addr byte
      (advance_pc _ _ _ _) rfl (add_offset base 10 4) ptrEq byteEq rfl atAddr
    intro d
    have valid := d.stable u now
    have grant := entry.platform.storeRAM (d.atState u) valid.kept valid.machine addr atAddr
    have expected : value.truncate 8 = byte := short_prefix small
    rw [← expected]
    exact store_tag grant ((read_put_other _ _ _ _ (by decide)).trans ptr1) x12
  let s3 := advance s2 (base + 16#64) .x10 (addr + 1#64)
  have e3 : Spine layout base initial s2 [event base 4] s3 := by
    apply uniform_linear entry ctx2 4 (base + 14#64) (base + 16#64) .x10 (addr + 1#64) rfl (by decide)
      (store_pc _ _ _ _ _) rfl (add_offset base 14 2) rfl rfl
    intro d
    exact increment_pointer _ _ ((read_put_other _ _ _ _ (by decide)).trans
      ((storeOther _ _ _ _ _ _ (by decide) (by decide)).trans ptr1))
  obtain ⟨t, rest, ret, result⟩ := return_at (s := s3) entry (advance_context ctx2 (base + 16#64) .x10 (addr + 1#64) rfl) 5 (.inl rfl)
    (advance_pc _ _ _ _)
  exact ⟨t, e1.trans (e2.trans (e3.trans rest)), ret, result.trans (advance_written _ _ _ _ (by decide))⟩


private theorem nonzero_at {layout : Placement} {initial s : Machine} {base : Address}
    (entry : Entry layout initial base) (ctx : Context layout base initial s)
    (index : Fin 22) (offset : BitVec 13) (loc fall target : Nat) (targetSmall : target < 68)
    (targetEven : target % 2 = 0) (nextEq : loc + 4 = fall)
    (site : (siteAt index).offset = loc) (width : (siteAt index).encoding.width = 4)
    (branch : (siteAt index).scalar = .BTYPE (offset, .Regidx 0#5, .Regidx 7#5, .BNE))
    (displacement : BitVec.ofNat 64 loc + sign_extend (m := 64) offset = BitVec.ofNat 64 target)
    (pc : s.regs.get? .PC = some (base + BitVec.ofNat 64 loc)) (value : Address)
    (r7 : s.regs.get? .x7 = some value) :
    Spine layout base initial s [event base index]
      (branched s (base + BitVec.ofNat 64 fall) (base + BitVec.ofNat 64 target) (decide (value ≠ 0#64))) := by
  let before := put s .nextPC (base + BitVec.ofNat 64 fall)
  have env := ctx.kept.trans (update_keeps s .nextPC (base + BitVec.ofNat 64 fall) rfl)
  have here : before.regs.get? .PC = some (base + BitVec.ofNat 64 loc) :=
    (read_put_other _ _ _ _ (by decide)).trans pc
  have r7b : before.regs.get? .x7 = some value :=
    (read_put_other _ _ _ _ (by decide)).trans r7
  have targetEq : base + BitVec.ofNat 64 loc + sign_extend (m := 64) offset = base + BitVec.ofNat 64 target := by
    rw [BitVec.add_assoc, displacement]
  have aligned : Sail.BitVec.access (base + BitVec.ofNat 64 loc + sign_extend (m := 64) offset) 0 = 0#1 := by
    rw [targetEq]
    exact insn_target entry target targetSmall targetEven
  refine uniform_branch_step entry ctx index (base + BitVec.ofNat 64 loc) (base + BitVec.ofNat 64 fall)
    (base + BitVec.ofNat 64 target) (decide (value ≠ 0#64)) pc (by rw [site]) ?_ ?_ ?_ ?_
  · rw [width, add_offset base loc 4, nextEq]
  · unfold observe; rw [branch]
  · unfold observe; rw [branch]
  · rw [branch]
    intro d
    have c := (entry.platform.profile (d.atState before) ⟨env.protectedRegisters, env.tags, env.effects, env.counter, env.choice⟩).1
    have exec := branch_nonzero (d.atState before) (base + BitVec.ofNat 64 loc) value offset here r7b aligned c
    rw [targetEq] at exec
    by_cases zero : value = 0#64 <;> simpa [zero] using exec

private theorem count_round {layout : Placement} {initial s : Machine} {base : Address}
    (entry : Entry layout initial base) (ctx : Context layout base initial s) (word : BitVec 64) (n : Nat)
    (pc : s.regs.get? .PC = some (base + 22#64))
    (r7 : s.regs.get? .x7 = some word) (r6 : s.regs.get? .x6 = some (BitVec.ofNat 64 n)) :
    ∃ t, Spine layout base initial s [event base 8, event base 9, event base 10] t ∧ Context layout base initial t ∧
      t.regs.get? .PC = some (if word >>> 8 = 0#64 then base + 32#64 else base + 22#64) ∧
      t.regs.get? .x7 = some (word >>> 8) ∧ t.regs.get? .x6 = some (BitVec.ofNat 64 (n + 1)) ∧
      t.regs.get? .x10 = s.regs.get? .x10 ∧ t.regs.get? .x12 = s.regs.get? .x12 := by
  let count := BitVec.ofNat 64 (n + 1)
  let rem := word >>> 8
  let s1 := advance s (base + 24#64) .x6 count
  have ctx1 := advance_context ctx (base + 24#64) .x6 count rfl
  have e1 : Spine layout base initial s [event base 8] s1 := by
    apply uniform_linear entry ctx 8 (base + 22#64) (base + 24#64) .x6 count rfl (by decide)
      pc rfl (add_offset base 22 2) rfl rfl
    intro d
    rw [show count = BitVec.ofNat 64 n + 1#64 from BitVec.ofNat_add n 1]
    exact increment_count _ _ ((read_put_other (d.atState s) .nextPC .x6 (base + 24#64) (by decide)).trans r6)
  let s2 := advance s1 (base + 28#64) .x7 rem
  have ctx2 := advance_context ctx1 (base + 28#64) .x7 rem rfl
  have e2 : Spine layout base initial s1 [event base 9] s2 := by
    apply uniform_linear entry ctx1 9 (base + 24#64) (base + 28#64) .x7 rem rfl (by decide)
      (advance_pc _ _ _ _) rfl (add_offset base 24 4) rfl rfl
    intro d
    exact count_shift _ _ ((read_put_other (d.atState s1) .nextPC .x7 (base + 28#64) (by decide)).trans
      ((advance_other _ _ _ _ _ (by decide) (by decide) (by decide)).trans r7))
  let take := decide (rem ≠ 0#64)
  let t := branched s2 (base + 32#64) (base + 22#64) take
  have remReg : s2.regs.get? .x7 = some rem := advance_written _ _ _ _ (by decide)
  have e3 : Spine layout base initial s2 [event base 10] t :=
    nonzero_at entry ctx2 10 (-6) 28 32 22 (by decide) (by decide) rfl rfl rfl rfl rfl
      (advance_pc _ _ _ _) rem remReg
  refine ⟨t, e1.trans (e2.trans e3), branch_context ctx2 _ _ _, ?_, ?_, ?_, ?_, ?_⟩
  · have observed := branch_pc s2 (base + 32#64) (base + 22#64) take
    by_cases hz : word >>> 8 = 0#64 <;> simpa [take, t, rem, hz] using observed
  · exact (branch_other _ _ _ _ _ (by decide) (by decide)).trans remReg
  · exact (branch_other _ _ _ _ _ (by decide) (by decide)).trans
      ((advance_other _ _ _ _ _ (by decide) (by decide) (by decide)).trans (advance_written _ _ _ _ (by decide)))
  · exact (branch_other _ _ _ _ _ (by decide) (by decide)).trans
      ((advance_other _ _ _ _ _ (by decide) (by decide) (by decide)).trans
        (advance_other _ _ _ _ _ (by decide) (by decide) (by decide)))
  · exact (branch_other _ _ _ _ _ (by decide) (by decide)).trans
      ((advance_other _ _ _ _ _ (by decide) (by decide) (by decide)).trans
        (advance_other _ _ _ _ _ (by decide) (by decide) (by decide)))

private theorem count_loop {layout : Placement} {initial s : Machine} {base : Address}
    (entry : Entry layout initial base) (ctx : Context layout base initial s)
    (word : BitVec 64) (acc n : Nat) (size : lengthBytes word = n)
    (pc : s.regs.get? .PC = some (if n = 0 then base + 32#64 else base + 22#64))
    (r7 : s.regs.get? .x7 = some word) (r6 : s.regs.get? .x6 = some (BitVec.ofNat 64 acc)) :
    ∃ t, Spine layout base initial s (countTrace base n) t ∧ Context layout base initial t ∧
      t.regs.get? .PC = some (base + 32#64) ∧ t.regs.get? .x6 = some (BitVec.ofNat 64 (acc + n)) ∧
      t.regs.get? .x10 = s.regs.get? .x10 ∧ t.regs.get? .x12 = s.regs.get? .x12 := by
  induction n generalizing s word acc with
  | zero => exact ⟨s, .done s, ctx, pc, r6, rfl, rfl⟩
  | succ n ih =>
    have start : s.regs.get? .PC = some (base + 22#64) := by simpa using pc
    obtain ⟨u, first, uctx, upc, wordReg, countReg, ptr, tagReg⟩ := count_round entry ctx word acc start r7 r6
    have rem : lengthBytes (word >>> 8) = n := by rw [lengthBytes_shift, size]; omega
    have nextPC : u.regs.get? .PC = some (if n = 0 then base + 32#64 else base + 22#64) := by
      by_cases z : n = 0
      · have h := (lengthBytes_zero (word >>> 8)).mp (rem.trans z)
        simpa [z, h] using upc
      · have h : word >>> 8 ≠ 0#64 := fun eq => z (rem.symm.trans ((lengthBytes_zero _).mpr eq))
        simpa [z, h] using upc
    obtain ⟨t, tail, frame, finish, answer, finalPtr, finalTag⟩ :=
      ih uctx (word >>> 8) (acc + 1) rem nextPC wordReg countReg
    exact ⟨t, first.trans tail, frame, finish, by simpa [Nat.add_assoc, Nat.add_comm 1 n] using answer,
      finalPtr.trans ptr, finalTag.trans tagReg⟩


private theorem write_round {layout : Placement} {initial s : Machine} {base : Address}
    (entry : Entry layout initial base) (ctx : Context layout base initial s) (n : Nat) (small : n < 8)
    (pc : s.regs.get? .PC = some (base + 48#64)) (counter : s.regs.get? .x7 = some (bitCount (n + 1)))
    (addr : Address) (pointerReg : s.regs.get? .x10 = some addr) (within : (output initial).Contains addr) :
    ∃ t, Spine layout base initial s
      [event base 16, event base 17, event base 18 addr (Discv5.StoreBE.byteAt (inputValue initial) n),
        event base 19, event base 20] t ∧ Context layout base initial t ∧
      t.regs.get? .PC = some (if n = 0 then base + 64#64 else base + 48#64) ∧
      t.regs.get? .x7 = some (bitCount n) ∧ t.regs.get? .x10 = some (addr + 1#64) := by
  let next := bitCount n
  let word := inputValue initial
  let shifted := word >>> (next.toNat % 64)
  let byte := Discv5.StoreBE.byteAt word n
  have shiftByte : shifted.truncate 8 = byte := Discv5.StoreBE.shifted_byte _ _ small
  let s1 := advance s (base + 50#64) .x7 next
  have ctx1 := advance_context ctx (base + 50#64) .x7 next rfl
  have e1 : Spine layout base initial s [event base 16] s1 := by
    apply uniform_linear entry ctx 16 (base + 48#64) (base + 50#64) .x7 next rfl (by decide)
      pc rfl (add_offset base 48 2) rfl rfl
    intro d
    rw [show next = bitCount (n + 1) - 8#64 from (Discv5.StoreBE.decrement_count n).symm]
    exact decrement_shift _ _ ((read_put_other (d.atState s) .nextPC .x7 (base + 50#64) (by decide)).trans counter)
  let s2 := advance s1 (base + 54#64) .x28 shifted
  have ctx2 := advance_context ctx1 (base + 54#64) .x28 shifted rfl
  have e2 : Spine layout base initial s1 [event base 17] s2 := by
    let before := put s1 .nextPC (base + 54#64)
    have ctxBefore := ctx1.keep (update_keeps s1 .nextPC (base + 54#64) rfl) rfl
    have r11 : before.regs.get? .x11 = some word :=
      (ctxBefore.kept.protectedRegisters .x11 rfl).trans entry.lengthValue
    have r7 : before.regs.get? .x7 = some next :=
      (read_put_other _ _ _ _ (by decide)).trans (advance_written _ _ _ _ (by decide))
    apply uniform_linear entry ctx1 17 (base + 50#64) (base + 54#64) .x28 shifted rfl (by decide)
      (advance_pc _ _ _ _) rfl (add_offset base 50 4) rfl rfl
    intro d
    exact shift_length (d.atState before) next word r7 r11
  have ptr2 : s2.regs.get? .x10 = some addr :=
    (advance_other _ _ _ _ _ (by decide) (by decide) (by decide)).trans
      ((advance_other _ _ _ _ _ (by decide) (by decide) (by decide)).trans pointerReg)
  let s3 := storePost layout s2 (base + 58#64) addr byte
  have ctx3 := store_context entry ctx2 (base + 58#64) addr byte within
  have e3 : Spine layout base initial s2 [event base 18 addr byte] s3 := by
    let u := put s2 .nextPC (base + 58#64)
    have now := ctx2.keep (update_keeps s2 .nextPC (base + 58#64) rfl) rfl
    have x28 : u.regs.get? .x28 = some shifted :=
      (read_put_other _ _ _ _ (by decide)).trans (advance_written _ _ _ _ (by decide))
    have ptrEq : pointer s2 = addr := by change (s2.regs.get? .x10).getD 0 = _; rw [ptr2]; rfl
    have byteEq : storeValue s2 (siteAt 18) = byte := by
      change ((s2.regs.get? .x28).getD 0).truncate 8 = _
      rw [advance_written _ _ _ _ (by decide)]
      exact shiftByte
    apply uniform_store_step entry ctx2 18 (base + 54#64) (base + 58#64) addr byte
      (advance_pc _ _ _ _) rfl (add_offset base 54 4) ptrEq byteEq rfl within
    intro d
    have valid := d.stable u now
    have grant := entry.platform.storeRAM (d.atState u) valid.kept valid.machine addr within
    rw [← shiftByte]
    exact store_length_byte grant ((read_put_other _ _ _ _ (by decide)).trans ptr2) x28
  let s4 := advance s3 (base + 60#64) .x10 (addr + 1#64)
  have ctx4 := advance_context ctx3 (base + 60#64) .x10 (addr + 1#64) rfl
  have e4 : Spine layout base initial s3 [event base 19] s4 := by
    apply uniform_linear entry ctx3 19 (base + 58#64) (base + 60#64) .x10 (addr + 1#64) rfl (by decide)
      (store_pc _ _ _ _ _) rfl (add_offset base 58 2) rfl rfl
    intro d
    exact increment_pointer _ _ ((read_put_other _ _ _ _ (by decide)).trans
      ((storeOther _ _ _ _ _ _ (by decide) (by decide)).trans ptr2))
  have nextReg : s4.regs.get? .x7 = some next :=
    (advance_other _ _ _ _ _ (by decide) (by decide) (by decide)).trans
      ((storeOther _ _ _ _ _ _ (by decide) (by decide)).trans
        ((advance_other _ _ _ _ _ (by decide) (by decide) (by decide)).trans
          (advance_written _ _ _ _ (by decide))))
  let take := decide (next ≠ 0#64)
  let t := branched s4 (base + 64#64) (base + 48#64) take
  have e5 : Spine layout base initial s4 [event base 20] t :=
    nonzero_at entry ctx4 20 (-12) 60 64 48 (by decide) (by decide) rfl rfl rfl rfl rfl
      (advance_pc _ _ _ _) next nextReg
  refine ⟨t, e1.trans (e2.trans (e3.trans (e4.trans e5))), branch_context ctx4 _ _ _, ?_, ?_, ?_⟩
  · have observed := branch_pc s4 (base + 64#64) (base + 48#64) take
    have z : next = 0#64 ↔ n = 0 := Discv5.StoreBE.count_zero_iff n (by omega)
    by_cases h : n = 0
    · have zero := z.mpr h
      simpa [take, t, h, zero] using observed
    · have nz : next ≠ 0#64 := fun eq => h (z.mp eq)
      simpa [take, t, h, nz] using observed
  · exact (branch_other _ _ _ _ _ (by decide) (by decide)).trans nextReg
  · exact (branch_other _ _ _ _ _ (by decide) (by decide)).trans (advance_written _ _ _ _ (by decide))

private theorem write_loop {layout : Placement} {initial s : Machine} {base : Address}
    (entry : Entry layout initial base) (ctx : Context layout base initial s) (i n : Nat) (bound : n ≤ 8)
    (fit : i + n ≤ (output initial).size)
    (pc : s.regs.get? .PC = some (if n = 0 then base + 64#64 else base + 48#64))
    (counter : s.regs.get? .x7 = some (bitCount n))
    (ptr : s.regs.get? .x10 = some (pointer initial + BitVec.ofNat 64 i)) :
    ∃ t, Spine layout base initial s (writeTrace base (inputValue initial) n (pointer initial + BitVec.ofNat 64 i)) t ∧
      t.regs.get? .PC = some (link initial) ∧
      t.regs.get? .x10 = some (pointer initial + BitVec.ofNat 64 (i + n)) := by
  induction n generalizing s i with
  | zero =>
    obtain ⟨t, run, ret, value⟩ := return_at entry ctx 21 (.inr rfl) pc
    exact ⟨t, run, ret, value.trans ptr⟩
  | succ n ih =>
    have start : s.regs.get? .PC = some (base + 48#64) := by simpa using pc
    have within : (output initial).Contains (pointer initial + BitVec.ofNat 64 i) :=
      in_region entry.outputExtent i (by omega)
    obtain ⟨u, first, context, nextPC, count, pointerReg⟩ := write_round entry ctx n (by omega) start counter _ ptr within
    have nextPtr : u.regs.get? .x10 = some (pointer initial + BitVec.ofNat 64 (i + 1)) := by
      rw [pointerReg, add_offset (pointer initial) i 1]
    obtain ⟨t, tail, ret, value⟩ := ih context (i + 1) (by omega) (by omega) nextPC count nextPtr
    rw [← add_offset (pointer initial) i 1] at tail
    refine ⟨t, first.trans tail, ret, ?_⟩
    simpa [Nat.add_assoc, Nat.add_comm 1 n] using value


private theorem long_start {layout : Placement} {initial s : Machine} {base : Address}
    (entry : Entry layout initial base) (ctx : Context layout base initial s)
    (pc : s.regs.get? .PC = some (base + 18#64)) (large : ¬ (inputValue initial).toNat ≤ 55) :
    ∃ t, Spine layout base initial s ([event base 6, event base 7] ++
      countTrace base (lengthBytes (inputValue initial))) t ∧ Context layout base initial t ∧
      t.regs.get? .PC = some (base + 32#64) ∧
      t.regs.get? .x6 = some (BitVec.ofNat 64 (lengthBytes (inputValue initial))) ∧
      t.regs.get? .x10 = s.regs.get? .x10 ∧ t.regs.get? .x12 = s.regs.get? .x12 := by
  let value := inputValue initial
  let s1 := advance s (base + 20#64) .x7 value
  have ctx1 := advance_context ctx (base + 20#64) .x7 value rfl
  have e1 : Spine layout base initial s [event base 6] s1 := by
    let before := put s .nextPC (base + 20#64)
    have known := (ctx.kept.trans (update_keeps s .nextPC (base + 20#64) rfl)).protectedRegisters .x11 rfl
    apply uniform_linear entry ctx 6 (base + 18#64) (base + 20#64) .x7 value rfl (by decide)
      pc rfl (add_offset base 18 2) rfl rfl
    intro d
    exact move_length (d.atState before) value (known.trans entry.lengthValue)
  let s2 := advance s1 (base + 22#64) .x6 0#64
  have ctx2 := advance_context ctx1 (base + 22#64) .x6 0#64 rfl
  have e2 : Spine layout base initial s1 [event base 7] s2 := by
    apply uniform_linear entry ctx1 7 (base + 20#64) (base + 22#64) .x6 0#64 rfl (by decide)
      (advance_pc _ _ _ _) rfl (add_offset base 20 2) rfl rfl
    intro d
    exact reset_count _
  have nonzero : lengthBytes value ≠ 0 := by
    have h := lengthBytes_positive value (by exact Nat.lt_of_not_ge large)
    omega
  have startPC : s2.regs.get? .PC = some (if lengthBytes value = 0 then base + 32#64 else base + 22#64) := by
    rw [if_neg nonzero]
    exact advance_pc _ _ _ _
  have r7 : s2.regs.get? .x7 = some value :=
    (advance_other _ _ _ _ _ (by decide) (by decide) (by decide)).trans
      (advance_written _ _ _ _ (by decide))
  obtain ⟨t, tail, frame, ret, count, ptr, tagReg⟩ := count_loop entry ctx2 value 0 (lengthBytes value)
    rfl startPC r7 (advance_written _ _ _ _ (by decide))
  refine ⟨t, e1.trans (e2.trans tail), frame, ret, ?_, ?_, ?_⟩
  · simpa using count
  · exact ptr.trans ((advance_other _ _ _ _ _ (by decide) (by decide) (by decide)).trans
      (advance_other _ _ _ _ _ (by decide) (by decide) (by decide)))
  · exact tagReg.trans ((advance_other _ _ _ _ _ (by decide) (by decide) (by decide)).trans
      (advance_other _ _ _ _ _ (by decide) (by decide) (by decide)))

private theorem long_prefix {value tag : BitVec 64} (large : ¬ value.toNat ≤ 55) :
    (tag + 55#64 + BitVec.ofNat 64 (lengthBytes value)).truncate 8 = prefixByte value tag := by
  unfold prefixByte
  rw [if_neg large, BitVec.truncate_eq_setWidth, BitVec.setWidth_add _ _ (by decide),
    BitVec.setWidth_add _ _ (by decide), BitVec.setWidth_ofNat_of_le (by decide),
    BitVec.ofNat_add, BitVec.ofNat_add]
  rw [BitVec.setWidth_ofNat_of_le (by decide : 8 ≤ 64)]
  rfl

private theorem long_finish {layout : Placement} {initial s : Machine} {base : Address}
    (entry : Entry layout initial base) (ctx : Context layout base initial s)
    (pc : s.regs.get? .PC = some (base + 32#64))
    (count : s.regs.get? .x6 = some (BitVec.ofNat 64 (lengthBytes (inputValue initial))))
    (ptr : s.regs.get? .x10 = some (pointer initial)) (tagReg : s.regs.get? .x12 = some (tag initial))
    (large : ¬ (inputValue initial).toNat ≤ 55) :
    ∃ t, Spine layout base initial s
      ([event base 11, event base 12, event base 13 (pointer initial) (prefixByte (inputValue initial) (tag initial)),
        event base 14, event base 15] ++
        writeTrace base (inputValue initial) (lengthBytes (inputValue initial)) (pointer initial + 1#64)) t ∧
      t.regs.get? .PC = some (link initial) ∧
      t.regs.get? .x10 = some (pointer initial + BitVec.ofNat 64 ((output initial).size)) := by
  let addr := pointer initial
  let n := lengthBytes (inputValue initial)
  let hdrTag := tag initial + 55#64
  let outTag := hdrTag + BitVec.ofNat 64 n
  let byte := prefixByte (inputValue initial) (tag initial)
  let s1 := advance s (base + 36#64) .x12 hdrTag
  have ctx1 := advance_context ctx (base + 36#64) .x12 hdrTag rfl
  have e1 : Spine layout base initial s [event base 11] s1 := by
    apply uniform_linear entry ctx 11 (base + 32#64) (base + 36#64) .x12 hdrTag rfl (by decide)
      pc rfl (add_offset base 32 4) rfl rfl
    intro d
    exact add_tag_offset _ _ ((read_put_other (d.atState s) .nextPC .x12 (base + 36#64) (by decide)).trans tagReg)
  let s2 := advance s1 (base + 38#64) .x12 outTag
  have ctx2 := advance_context ctx1 (base + 38#64) .x12 outTag rfl
  have e2 : Spine layout base initial s1 [event base 12] s2 := by
    let u := put s1 .nextPC (base + 38#64)
    have x12 : u.regs.get? .x12 = some hdrTag :=
      (read_put_other _ _ _ _ (by decide)).trans (advance_written _ _ _ _ (by decide))
    have x6 : u.regs.get? .x6 = some (BitVec.ofNat 64 n) :=
      (read_put_other _ _ _ _ (by decide)).trans
        ((advance_other _ _ _ _ _ (by decide) (by decide) (by decide)).trans count)
    apply uniform_linear entry ctx1 12 (base + 36#64) (base + 38#64) .x12 outTag rfl (by decide)
      (advance_pc _ _ _ _) rfl (add_offset base 36 2) rfl rfl
    intro d
    exact long_tag (d.atState u) _ _ x12 x6
  let s3 := storePost layout s2 (base + 42#64) addr byte
  have size : (output initial).size = n + 1 := by
    change (reference (inputValue initial) (tag initial)).length = _
    rw [reference_length, if_neg large]
  have inside : (output initial).Contains addr := by
    have h := in_region (r := output initial) entry.outputExtent 0 (by rw [size]; omega)
    simpa [addr, output] using h
  have ctx3 := store_context entry ctx2 (base + 42#64) addr byte inside
  have ptr2 : s2.regs.get? .x10 = some addr :=
    (advance_other _ _ _ _ _ (by decide) (by decide) (by decide)).trans
      ((advance_other _ _ _ _ _ (by decide) (by decide) (by decide)).trans ptr)
  have byteRelation : outTag.truncate 8 = byte := long_prefix large
  have e3 : Spine layout base initial s2 [event base 13 addr byte] s3 := by
    let u := put s2 .nextPC (base + 42#64)
    have now := ctx2.keep (update_keeps s2 .nextPC (base + 42#64) rfl) rfl
    have x12 : u.regs.get? .x12 = some outTag :=
      (read_put_other _ _ _ _ (by decide)).trans (advance_written _ _ _ _ (by decide))
    have ptrEq : pointer s2 = addr := by change (s2.regs.get? .x10).getD 0 = _; rw [ptr2]; rfl
    have byteEq : storeValue s2 (siteAt 13) = byte := by
      change ((s2.regs.get? .x12).getD 0).truncate 8 = _
      rw [advance_written _ _ _ _ (by decide)]
      exact byteRelation
    apply uniform_store_step entry ctx2 13 (base + 38#64) (base + 42#64) addr byte
      (advance_pc _ _ _ _) rfl (add_offset base 38 4) ptrEq byteEq rfl inside
    intro d
    have valid := d.stable u now
    have grant := entry.platform.storeRAM (d.atState u) valid.kept valid.machine addr inside
    rw [← byteRelation]
    exact store_tag grant ((read_put_other _ _ _ _ (by decide)).trans ptr2) x12
  let s4 := advance s3 (base + 44#64) .x10 (addr + 1#64)
  have ctx4 := advance_context ctx3 (base + 44#64) .x10 (addr + 1#64) rfl
  have e4 : Spine layout base initial s3 [event base 14] s4 := by
    apply uniform_linear entry ctx3 14 (base + 42#64) (base + 44#64) .x10 (addr + 1#64) rfl (by decide)
      (store_pc _ _ _ _ _) rfl (add_offset base 42 2) rfl rfl
    intro d
    exact increment_pointer _ _ ((read_put_other _ _ _ _ (by decide)).trans
      ((storeOther _ _ _ _ _ _ (by decide) (by decide)).trans ptr2))
  let s5 := advance s4 (base + 48#64) .x7 (bitCount n)
  have ctx5 := advance_context ctx4 (base + 48#64) .x7 (bitCount n) rfl
  have e5 : Spine layout base initial s4 [event base 15] s5 := by
    let u := put s4 .nextPC (base + 48#64)
    have x6 : u.regs.get? .x6 = some (BitVec.ofNat 64 n) :=
      (read_put_other _ _ _ _ (by decide)).trans
        ((advance_other _ _ _ _ _ (by decide) (by decide) (by decide)).trans
          ((storeOther _ _ _ _ _ _ (by decide) (by decide)).trans
            ((advance_other _ _ _ _ _ (by decide) (by decide) (by decide)).trans
              ((advance_other _ _ _ _ _ (by decide) (by decide) (by decide)).trans count))))
    have scale : BitVec.ofNat 64 n <<< 3 = bitCount n := by
      rw [Discv5.StoreBE.initial_count]
      have small : n < 2^64 := by have := lengthBytes_bound (inputValue initial); omega
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt small]
    apply uniform_linear entry ctx4 15 (base + 44#64) (base + 48#64) .x7 (bitCount n) rfl (by decide)
      (advance_pc _ _ _ _) rfl (add_offset base 44 4) rfl rfl
    intro d
    rw [← scale]
    exact scale_shift (d.atState u) _ x6
  have nonzero : n ≠ 0 := by have := lengthBytes_positive (inputValue initial) (Nat.lt_of_not_ge large); omega
  have startPC : s5.regs.get? .PC = some (if n = 0 then base + 64#64 else base + 48#64) := by
    rw [if_neg nonzero]
    exact advance_pc _ _ _ _
  have startPtr : s5.regs.get? .x10 = some (addr + 1#64) :=
    (advance_other _ _ _ _ _ (by decide) (by decide) (by decide)).trans
      (advance_written _ _ _ _ (by decide))
  obtain ⟨t, tail, ret, value⟩ := write_loop entry ctx5 1 n (lengthBytes_bound _)
    (by rw [size]; omega) startPC (advance_written _ _ _ _ (by decide)) startPtr
  exact ⟨t, e1.trans (e2.trans (e3.trans (e4.trans (e5.trans tail)))), ret,
    by simpa [size, Nat.add_comm 1 n] using value⟩

theorem uniform_replay {layout : Placement} {s : Machine} {base : Address} (entry : Entry layout s base) :
    ∃ t, Spine layout base s s (callTrace s base) t ∧ t.regs.get? .PC = some (link s) ∧
      t.regs.get? .x10 = some (pointer s + BitVec.ofNat 64 (output s).size) := by
  obtain ⟨u, first, frame, pc, ptr, tagReg⟩ := compare_branch entry
  by_cases h : (inputValue s).toNat ≤ 55
  · obtain ⟨t, tail, ret, value⟩ := short entry frame (by simpa [h] using pc) ptr tagReg h
    have size : (output s).size = 1 := by
      change (reference (inputValue s) (tag s)).length = _
      rw [reference_length, if_pos h]
    exact ⟨t, by simpa [callTrace, h] using first.trans tail, ret, by simpa [size] using value⟩
  · obtain ⟨v, prefixRun, ctx, vpc, size, vptr, vtag⟩ := long_start entry frame (by simpa [h] using pc) h
    obtain ⟨t, tail, ret, value⟩ := long_finish entry ctx vpc size (vptr.trans ptr) (vtag.trans tagReg) h
    exact ⟨t, by simpa [callTrace, h, List.append_assoc] using first.trans (prefixRun.trans tail), ret, value⟩

end Scheduled

theorem replay {layout : Placement} {s : Machine} {base : Address} (entry : Entry layout s base) :
    ∃ t, Retires layout base s (callTrace s base) t ∧ t.regs.get? .PC = some (link s) ∧
      t.regs.get? .x10 = some (pointer s + BitVec.ofNat 64 (output s).size) := by
  obtain ⟨t, run, ret, value⟩ := Scheduled.uniform_replay entry
  exact ⟨t, run.serial, ret, value⟩

end Discv5.RLPHeader.RISCV64
