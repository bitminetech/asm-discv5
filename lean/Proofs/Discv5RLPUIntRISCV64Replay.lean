import Proofs.Discv5RLPUIntRISCV64Execute

set_option linter.unusedSimpArgs false

namespace Discv5.RLPUInt.RISCV64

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
    (index : Fin 25) (pc : before.regs.get? .PC = some (base + BitVec.ofNat 64 (siteAt index).offset))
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
    (index : Fin 25) (pc next : Address) (r : Register) (value : RegisterType r)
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
    (index : Fin 25) (pc fall target : Address) (take : Bool)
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
    (entry : Entry layout initial base) (off : Nat) (small : off < 76) (even : off % 2 = 0) :
    Sail.BitVec.access (base + BitVec.ofNat 64 off) 0 = 0#1 := by
  have bound := entry.codeExtent
  change base.toNat + 76 ≤ 2^64 at bound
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
  have small : i < 76 := by have len : Image.riscv64Bytes.length = 76 := rfl; omega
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
    (index : Fin 25) (pc next addr : Address) (value : BitVec 8)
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

/-- A memory edit preserves the integer encoder's executable context and commutes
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
    (index : Fin 25) (pc next : Address) (r : Register) (value : RegisterType r)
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
    (index : Fin 25) (pc fall target : Address) (take : Bool)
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
    (index : Fin 25) (pc next addr : Address) (value : BitVec 8)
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
    (index : Fin 25) (atIndex : index = 4 ∨ index = 9 ∨ index = 24)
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
    rcases atIndex with rfl | rfl | rfl <;> rfl
  have obs : observe address (siteAt index) (pointer s) (storeValue s (siteAt index)) =
      observe address (siteAt index) 0 0 := by rcases atIndex with rfl | rfl | rfl <;> rfl
  have noWrite : (observe address (siteAt index) 0 0).write = none := by
    rcases atIndex with rfl | rfl | rfl <;> rfl
  have run : Spine layout base initial s [event base index] t := by
    apply uniform_branch_step entry ctx index address fall dest true pc rfl rfl obs noWrite
    rw [instruction]
    intro d
    obtain ⟨compressed, pads⟩ := entry.platform.profile (d.atState before)
      ⟨live.protectedRegisters,live.tags,live.effects,live.counter,live.choice⟩
    exact run_link_return (d.atState before) dest fall linkReg (read_put _ _ _) aligned compressed pads
  exact ⟨t, run, branch_pc _ _ _ _, branch_other _ _ _ _ _ (by decide) (by decide)⟩

private theorem input_branch {layout : Placement} {s : Machine} {base : Address}
    (entry : Entry layout s base) :
    ∃ t, Spine layout base s s [event base 0] t ∧ Context layout base s t ∧
      t.regs.get? .PC = some (if inputValue s = 0#64 then base + 2#64 else base + 14#64) ∧
      t.regs.get? .x10 = some (pointer s) := by
  let take := decide (inputValue s ≠ 0#64)
  let t := branched s (base + 2#64) (base + 14#64) take
  have ctx := Context.refl entry
  have run : Spine layout base s s [event base 0] t := by
    let before := put s .nextPC (base + 2#64)
    have env := ctx.kept.trans (update_keeps s .nextPC (base + 2#64) rfl)
    have pc := (read_put_other s .nextPC .PC (base + 2#64) (by decide)).trans entry.pc
    have value := (env.protectedRegisters .x11 rfl).trans entry.lengthValue
    have aligned : Sail.BitVec.access (base + sign_extend (m := 64) (14 : BitVec 13)) 0 = 0#1 :=
      insn_target entry 14 (by decide) (by decide)

    apply uniform_branch_step entry ctx 0 base (base + 2#64) (base + 14#64) take entry.pc
      (BitVec.add_zero _).symm rfl rfl rfl
    intro d
    have c := (entry.platform.profile (d.atState before)
      ⟨env.protectedRegisters,env.tags,env.effects,env.counter,env.choice⟩).1
    have exec := branch_input (d.atState before) base (inputValue s) 14 pc value aligned c
    by_cases zero : inputValue s = 0#64 <;> simpa [take, zero] using exec
  refine ⟨t, run, branch_context ctx _ _ _, ?_, ?_⟩
  · have h := branch_pc s (base + 2#64) (base + 14#64) take
    by_cases zero : inputValue s = 0#64 <;> simpa [t, take, zero] using h
  · exact (branch_other _ _ _ _ _ (by decide) (by decide)).trans entry.pointerValue

private theorem compare_branch {layout : Placement} {initial s : Machine} {base : Address}
    (entry : Entry layout initial base) (ctx : Context layout base initial s)
    (pc : s.regs.get? .PC = some (base + 14#64))
    (ptr : s.regs.get? .x10 = some (pointer initial)) :
    ∃ t, Spine layout base initial s [event base 5, event base 6] t ∧ Context layout base initial t ∧
      t.regs.get? .PC = some (if (inputValue initial).toNat < 128 then base + 22#64 else base + 30#64) ∧
      t.regs.get? .x10 = some (pointer initial) := by
  let u := advance s (base + 18#64) .x5 128#64
  have ctxU := advance_context ctx (base + 18#64) .x5 128#64 rfl
  have e0 : Spine layout base initial s [event base 5] u := by
    apply uniform_linear entry ctx 5 (base + 14#64) (base + 18#64) .x5 128#64 rfl (by decide)
      pc rfl (add_offset base 14 4) rfl rfl
    intro d
    exact limit _
  let take := decide (¬ (inputValue initial).toNat < 128)
  let t := branched u (base + 22#64) (base + 30#64) take
  have e1 : Spine layout base initial u [event base 6] t := by
    let before := put u .nextPC (base + 22#64)
    have env := ctxU.kept.trans (update_keeps u .nextPC (base + 22#64) rfl)
    have r5 : before.regs.get? .x5 = some 128#64 :=
      (read_put_other _ _ _ _ (by decide)).trans (advance_written _ _ _ _ (by decide))
    have r11 : before.regs.get? .x11 = some (inputValue initial) :=
      (env.protectedRegisters .x11 rfl).trans entry.lengthValue
    have atPC : before.regs.get? .PC = some (base + 18#64) :=
      (read_put_other _ _ _ _ (by decide)).trans (advance_pc _ _ _ _)
    have aligned : Sail.BitVec.access (base + 18#64 + sign_extend (m := 64) (12 : BitVec 13)) 0 = 0#1 := by
      rw [show sign_extend (m := 64) (12 : BitVec 13) = 12#64 from rfl, add_offset base 18 12]
      exact insn_target entry 30 (by decide) (by decide)

    apply uniform_branch_step entry ctxU 6 (base + 18#64) (base + 22#64) (base + 30#64) take
      (advance_pc _ _ _ _) rfl (add_offset base 18 4) rfl rfl
    intro d
    have c := (entry.platform.profile (d.atState before)
      ⟨env.protectedRegisters,env.tags,env.effects,env.counter,env.choice⟩).1
    have exec := branch_shortness (d.atState before) (base + 18#64) 128#64 (inputValue initial) 12 atPC r5 r11 aligned c
    rw [show sign_extend (m := 64) (12 : BitVec 13) = 12#64 from rfl, add_offset base 18 12] at exec
    simpa [take] using exec
  refine ⟨t, e0.trans e1, branch_context ctxU _ _ _, ?_, ?_⟩
  · have h := branch_pc u (base + 22#64) (base + 30#64) take
    by_cases small : (inputValue initial).toNat < 128 <;> simpa [take, t, small] using h
  · exact (branch_other _ _ _ _ _ (by decide) (by decide)).trans
      ((advance_other _ _ _ _ _ (by decide) (by decide) (by decide)).trans ptr)

private theorem nonzero_at {layout : Placement} {initial s : Machine} {base : Address}
    (entry : Entry layout initial base) (ctx : Context layout base initial s)
    (index : Fin 25) (offset : BitVec 13) (loc fall target : Nat) (targetSmall : target < 76)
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
    have c := (entry.platform.profile (d.atState before)
      ⟨env.protectedRegisters,env.tags,env.effects,env.counter,env.choice⟩).1
    have exec := branch_nonzero (d.atState before) (base + BitVec.ofNat 64 loc) value offset here r7b aligned c
    rw [targetEq] at exec
    by_cases zero : value = 0#64 <;> simpa [zero] using exec

private theorem count_round {layout : Placement} {initial s : Machine} {base : Address}
    (entry : Entry layout initial base) (ctx : Context layout base initial s) (word : BitVec 64) (n : Nat)
    (pc : s.regs.get? .PC = some (base + 34#64))
    (r7 : s.regs.get? .x7 = some word) (r6 : s.regs.get? .x6 = some (BitVec.ofNat 64 n)) :
    ∃ t, Spine layout base initial s [event base 12, event base 13, event base 14] t ∧ Context layout base initial t ∧
      t.regs.get? .PC = some (if word >>> 8 = 0#64 then base + 44#64 else base + 34#64) ∧
      t.regs.get? .x7 = some (word >>> 8) ∧ t.regs.get? .x6 = some (BitVec.ofNat 64 (n + 1)) ∧
      t.regs.get? .x10 = s.regs.get? .x10 ∧ t.regs.get? .x12 = s.regs.get? .x12 := by
  let count := BitVec.ofNat 64 (n + 1)
  let rem := word >>> 8
  let s1 := advance s (base + 36#64) .x6 count
  have ctx1 := advance_context ctx (base + 36#64) .x6 count rfl
  have e1 : Spine layout base initial s [event base 12] s1 := by
    apply uniform_linear entry ctx 12 (base + 34#64) (base + 36#64) .x6 count rfl (by decide)
      pc rfl (add_offset base 34 2) rfl rfl
    intro d
    rw [show count = BitVec.ofNat 64 n + 1#64 from BitVec.ofNat_add n 1]
    exact increment_count _ _ ((read_put_other s .nextPC .x6 (base + 36#64) (by decide)).trans r6)
  let s2 := advance s1 (base + 40#64) .x7 rem
  have ctx2 := advance_context ctx1 (base + 40#64) .x7 rem rfl
  have e2 : Spine layout base initial s1 [event base 13] s2 := by
    apply uniform_linear entry ctx1 13 (base + 36#64) (base + 40#64) .x7 rem rfl (by decide)
      (advance_pc _ _ _ _) rfl (add_offset base 36 4) rfl rfl
    intro d
    exact count_shift _ _ ((read_put_other s1 .nextPC .x7 (base + 40#64) (by decide)).trans
      ((advance_other _ _ _ _ _ (by decide) (by decide) (by decide)).trans r7))
  let take := decide (rem ≠ 0#64)
  let t := branched s2 (base + 44#64) (base + 34#64) take
  have remReg : s2.regs.get? .x7 = some rem := advance_written _ _ _ _ (by decide)
  have e3 : Spine layout base initial s2 [event base 14] t :=
    nonzero_at entry ctx2 14 (-6) 40 44 34 (by decide) (by decide) rfl rfl rfl rfl rfl
      (advance_pc _ _ _ _) rem remReg
  refine ⟨t, e1.trans (e2.trans e3), branch_context ctx2 _ _ _, ?_, ?_, ?_, ?_, ?_⟩
  · have observed := branch_pc s2 (base + 44#64) (base + 34#64) take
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
    (pc : s.regs.get? .PC = some (if n = 0 then base + 44#64 else base + 34#64))
    (r7 : s.regs.get? .x7 = some word) (r6 : s.regs.get? .x6 = some (BitVec.ofNat 64 acc)) :
    ∃ t, Spine layout base initial s (countTrace base n) t ∧ Context layout base initial t ∧
      t.regs.get? .PC = some (base + 44#64) ∧ t.regs.get? .x6 = some (BitVec.ofNat 64 (acc + n)) ∧
      t.regs.get? .x10 = s.regs.get? .x10 ∧ t.regs.get? .x12 = s.regs.get? .x12 := by
  induction n generalizing s word acc with
  | zero => exact ⟨s, .done s, ctx, pc, r6, rfl, rfl⟩
  | succ n ih =>
    have start : s.regs.get? .PC = some (base + 34#64) := by simpa using pc
    obtain ⟨u, first, uctx, upc, wordReg, countReg, ptr, tagReg⟩ := count_round entry ctx word acc start r7 r6
    have rem : lengthBytes (word >>> 8) = n := by rw [lengthBytes_shift, size]; omega
    have nextPC : u.regs.get? .PC = some (if n = 0 then base + 44#64 else base + 34#64) := by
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
    (pc : s.regs.get? .PC = some (base + 58#64)) (counter : s.regs.get? .x7 = some (bitCount (n + 1)))
    (addr : Address) (pointerReg : s.regs.get? .x10 = some addr) (within : (output initial).Contains addr) :
    ∃ t, Spine layout base initial s
      [event base 19, event base 20, event base 21 addr (Discv5.StoreBE.byteAt (inputValue initial) n),
        event base 22, event base 23] t ∧ Context layout base initial t ∧
      t.regs.get? .PC = some (if n = 0 then base + 74#64 else base + 58#64) ∧
      t.regs.get? .x7 = some (bitCount n) ∧ t.regs.get? .x10 = some (addr + 1#64) := by
  let next := bitCount n
  let word := inputValue initial
  let shifted := word >>> (next.toNat % 64)
  let byte := Discv5.StoreBE.byteAt word n
  have shiftByte : shifted.truncate 8 = byte := Discv5.StoreBE.shifted_byte _ _ small
  let s1 := advance s (base + 60#64) .x7 next
  have ctx1 := advance_context ctx (base + 60#64) .x7 next rfl
  have e1 : Spine layout base initial s [event base 19] s1 := by
    apply uniform_linear entry ctx 19 (base + 58#64) (base + 60#64) .x7 next rfl (by decide)
      pc rfl (add_offset base 58 2) rfl rfl
    intro d
    rw [show next = bitCount (n + 1) - 8#64 from (Discv5.StoreBE.decrement_count n).symm]
    exact decrement_shift _ _ ((read_put_other s .nextPC .x7 (base + 60#64) (by decide)).trans counter)
  let s2 := advance s1 (base + 64#64) .x28 shifted
  have ctx2 := advance_context ctx1 (base + 64#64) .x28 shifted rfl
  have e2 : Spine layout base initial s1 [event base 20] s2 := by
    let before := put s1 .nextPC (base + 64#64)
    have ctxBefore := ctx1.keep (update_keeps s1 .nextPC (base + 64#64) rfl) rfl
    have r11 : before.regs.get? .x11 = some word :=
      (ctxBefore.kept.protectedRegisters .x11 rfl).trans entry.lengthValue
    have r7 : before.regs.get? .x7 = some next :=
      (read_put_other _ _ _ _ (by decide)).trans (advance_written _ _ _ _ (by decide))
    apply uniform_linear entry ctx1 20 (base + 60#64) (base + 64#64) .x28 shifted rfl (by decide)
      (advance_pc _ _ _ _) rfl (add_offset base 60 4) rfl rfl
    intro d
    exact shift_length (d.atState before) next word r7 r11
  have ptr2 : s2.regs.get? .x10 = some addr :=
    (advance_other _ _ _ _ _ (by decide) (by decide) (by decide)).trans
      ((advance_other _ _ _ _ _ (by decide) (by decide) (by decide)).trans pointerReg)
  let s3 := storePost layout s2 (base + 68#64) addr byte
  have ctx3 := store_context entry ctx2 (base + 68#64) addr byte within
  have e3 : Spine layout base initial s2 [event base 21 addr byte] s3 := by
    let u := put s2 .nextPC (base + 68#64)
    have now := ctx2.keep (update_keeps s2 .nextPC (base + 68#64) rfl) rfl
    have x28 : u.regs.get? .x28 = some shifted :=
      (read_put_other _ _ _ _ (by decide)).trans (advance_written _ _ _ _ (by decide))
    have ptrEq : pointer s2 = addr := by change (s2.regs.get? .x10).getD 0 = _; rw [ptr2]; rfl
    have byteEq : storeValue s2 (siteAt 21) = byte := by
      change ((s2.regs.get? .x28).getD 0).truncate 8 = _
      rw [advance_written _ _ _ _ (by decide)]
      exact shiftByte
    apply uniform_store_step entry ctx2 21 (base + 64#64) (base + 68#64) addr byte
      (advance_pc _ _ _ _) rfl (add_offset base 64 4) ptrEq byteEq rfl within
    intro d
    have same := d.stable u now
    have grant := entry.platform.storeRAM (d.atState u) same.kept same.machine addr within
    rw [← shiftByte]
    exact store_length_byte grant ((read_put_other _ _ _ _ (by decide)).trans ptr2) x28
  let s4 := advance s3 (base + 70#64) .x10 (addr + 1#64)
  have ctx4 := advance_context ctx3 (base + 70#64) .x10 (addr + 1#64) rfl
  have e4 : Spine layout base initial s3 [event base 22] s4 := by
    apply uniform_linear entry ctx3 22 (base + 68#64) (base + 70#64) .x10 (addr + 1#64) rfl (by decide)
      (store_pc _ _ _ _ _) rfl (add_offset base 68 2) rfl rfl
    intro d
    exact increment_pointer _ _ ((read_put_other _ _ _ _ (by decide)).trans
      ((storeOther _ _ _ _ _ _ (by decide) (by decide)).trans ptr2))
  have nextReg : s4.regs.get? .x7 = some next :=
    (advance_other _ _ _ _ _ (by decide) (by decide) (by decide)).trans
      ((storeOther _ _ _ _ _ _ (by decide) (by decide)).trans
        ((advance_other _ _ _ _ _ (by decide) (by decide) (by decide)).trans
          (advance_written _ _ _ _ (by decide))))
  let take := decide (next ≠ 0#64)
  let t := branched s4 (base + 74#64) (base + 58#64) take
  have e5 : Spine layout base initial s4 [event base 23] t :=
    nonzero_at entry ctx4 23 (-12) 70 74 58 (by decide) (by decide) rfl rfl rfl rfl rfl
      (advance_pc _ _ _ _) next nextReg
  refine ⟨t, e1.trans (e2.trans (e3.trans (e4.trans e5))), branch_context ctx4 _ _ _, ?_, ?_, ?_⟩
  · have observed := branch_pc s4 (base + 74#64) (base + 58#64) take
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
    (pc : s.regs.get? .PC = some (if n = 0 then base + 74#64 else base + 58#64))
    (counter : s.regs.get? .x7 = some (bitCount n))
    (ptr : s.regs.get? .x10 = some (pointer initial + BitVec.ofNat 64 i)) :
    ∃ t, Spine layout base initial s (writeTrace base (inputValue initial) n (pointer initial + BitVec.ofNat 64 i)) t ∧
      t.regs.get? .PC = some (link initial) ∧
      t.regs.get? .x10 = some (pointer initial + BitVec.ofNat 64 (i + n)) := by
  induction n generalizing s i with
  | zero =>
    obtain ⟨t, run, ret, value⟩ := return_at entry ctx 24 (.inr (.inr rfl)) pc
    exact ⟨t, run, ret, value.trans ptr⟩
  | succ n ih =>
    have start : s.regs.get? .PC = some (base + 58#64) := by simpa using pc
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
    (pc : s.regs.get? .PC = some (base + 30#64)) (large : ¬ (inputValue initial).toNat < 128) :
    ∃ t, Spine layout base initial s ([event base 10, event base 11] ++
      countTrace base (lengthBytes (inputValue initial))) t ∧ Context layout base initial t ∧
      t.regs.get? .PC = some (base + 44#64) ∧
      t.regs.get? .x6 = some (BitVec.ofNat 64 (lengthBytes (inputValue initial))) ∧
      t.regs.get? .x10 = s.regs.get? .x10 ∧ t.regs.get? .x12 = s.regs.get? .x12 := by
  let value := inputValue initial
  let s1 := advance s (base + 32#64) .x7 value
  have ctx1 := advance_context ctx (base + 32#64) .x7 value rfl
  have e1 : Spine layout base initial s [event base 10] s1 := by
    let before := put s .nextPC (base + 32#64)
    have known := (ctx.kept.trans (update_keeps s .nextPC (base + 32#64) rfl)).protectedRegisters .x11 rfl
    apply uniform_linear entry ctx 10 (base + 30#64) (base + 32#64) .x7 value rfl (by decide)
      pc rfl (add_offset base 30 2) rfl rfl
    intro d
    exact move_length (d.atState before) value (known.trans entry.lengthValue)
  let s2 := advance s1 (base + 34#64) .x6 0#64
  have ctx2 := advance_context ctx1 (base + 34#64) .x6 0#64 rfl
  have e2 : Spine layout base initial s1 [event base 11] s2 := by
    apply uniform_linear entry ctx1 11 (base + 32#64) (base + 34#64) .x6 0#64 rfl (by decide)
      (advance_pc _ _ _ _) rfl (add_offset base 32 2) rfl rfl
    intro d
    exact reset_count _
  have nonzero : lengthBytes value ≠ 0 := by
    have h := lengthBytes_positive value (Nat.le_of_not_gt large)
    omega
  have startPC : s2.regs.get? .PC = some (if lengthBytes value = 0 then base + 44#64 else base + 34#64) := by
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

private theorem long_finish {layout : Placement} {initial s : Machine} {base : Address}
    (entry : Entry layout initial base) (ctx : Context layout base initial s)
    (pc : s.regs.get? .PC = some (base + 44#64))
    (count : s.regs.get? .x6 = some (BitVec.ofNat 64 (lengthBytes (inputValue initial))))
    (ptr : s.regs.get? .x10 = some (pointer initial))
    (large : ¬ (inputValue initial).toNat < 128) :
    ∃ t, Spine layout base initial s
      ([event base 15, event base 16 (pointer initial) (prefixByte (inputValue initial)),
        event base 17, event base 18] ++
        writeTrace base (inputValue initial) (lengthBytes (inputValue initial)) (pointer initial + 1#64)) t ∧
      t.regs.get? .PC = some (link initial) ∧
      t.regs.get? .x10 = some (pointer initial + BitVec.ofNat 64 ((output initial).size)) := by
  let addr := pointer initial
  let n := lengthBytes (inputValue initial)
  let outTag := BitVec.ofNat 64 n + 128#64
  let byte := prefixByte (inputValue initial)
  let s2 := advance s (base + 48#64) .x28 outTag
  have ctx2 := advance_context ctx (base + 48#64) .x28 outTag rfl
  have e2 : Spine layout base initial s [event base 15] s2 := by
    apply uniform_linear entry ctx 15 (base + 44#64) (base + 48#64) .x28 outTag rfl (by decide)
      pc rfl (add_offset base 44 4) rfl rfl
    intro d
    exact add_tag_offset _ _ ((read_put_other _ _ _ _ (by decide)).trans count)
  let s3 := storePost layout s2 (base + 52#64) addr byte
  have size : (output initial).size = n + 1 := by
    change (reference (inputValue initial)).length = _
    rw [reference_length, if_neg large]
  have inside : (output initial).Contains addr := by
    have h := in_region (r := output initial) entry.outputExtent 0 (by rw [size]; omega)
    simpa [addr, output] using h
  have ctx3 := store_context entry ctx2 (base + 52#64) addr byte inside
  have ptr2 : s2.regs.get? .x10 = some addr :=
    (advance_other _ _ _ _ _ (by decide) (by decide) (by decide)).trans
      ptr
  have byteRelation : outTag.truncate 8 = byte := by
    have nz : inputValue initial ≠ 0#64 := fun z => by rw [z] at large; exact large (by decide)
    simp only [byte, prefixByte, if_neg nz, if_neg large, outTag, BitVec.truncate_eq_setWidth]
    change (BitVec.ofNat 64 n + BitVec.ofNat 64 128).setWidth 8 = _
    rw [← BitVec.ofNat_add, BitVec.setWidth_ofNat_of_le (by decide), Nat.add_comm]
  have e3 : Spine layout base initial s2 [event base 16 addr byte] s3 := by
    let u := put s2 .nextPC (base + 52#64)
    have now := ctx2.keep (update_keeps s2 .nextPC (base + 52#64) rfl) rfl
    have x28 : u.regs.get? .x28 = some outTag :=
      (read_put_other _ _ _ _ (by decide)).trans (advance_written _ _ _ _ (by decide))
    have ptrEq : pointer s2 = addr := by change (s2.regs.get? .x10).getD 0 = _; rw [ptr2]; rfl
    have byteEq : storeValue s2 (siteAt 16) = byte := by
      change ((s2.regs.get? .x28).getD 0).truncate 8 = _
      rw [advance_written _ _ _ _ (by decide)]
      exact byteRelation
    apply uniform_store_step entry ctx2 16 (base + 48#64) (base + 52#64) addr byte
      (advance_pc _ _ _ _) rfl (add_offset base 48 4) ptrEq byteEq rfl inside
    intro d
    have same := d.stable u now
    have grant := entry.platform.storeRAM (d.atState u) same.kept same.machine addr inside
    rw [← byteRelation]
    exact store_length_byte grant ((read_put_other _ _ _ _ (by decide)).trans ptr2) x28
  let s4 := advance s3 (base + 54#64) .x10 (addr + 1#64)
  have ctx4 := advance_context ctx3 (base + 54#64) .x10 (addr + 1#64) rfl
  have e4 : Spine layout base initial s3 [event base 17] s4 := by
    apply uniform_linear entry ctx3 17 (base + 52#64) (base + 54#64) .x10 (addr + 1#64) rfl (by decide)
      (store_pc _ _ _ _ _) rfl (add_offset base 52 2) rfl rfl
    intro d
    exact increment_pointer _ _ ((read_put_other _ _ _ _ (by decide)).trans
      ((storeOther _ _ _ _ _ _ (by decide) (by decide)).trans ptr2))
  let s5 := advance s4 (base + 58#64) .x7 (bitCount n)
  have ctx5 := advance_context ctx4 (base + 58#64) .x7 (bitCount n) rfl
  have e5 : Spine layout base initial s4 [event base 18] s5 := by
    let u := put s4 .nextPC (base + 58#64)
    have x6 : u.regs.get? .x6 = some (BitVec.ofNat 64 n) :=
      (read_put_other _ _ _ _ (by decide)).trans
        ((advance_other _ _ _ _ _ (by decide) (by decide) (by decide)).trans
          ((storeOther _ _ _ _ _ _ (by decide) (by decide)).trans
            ((advance_other _ _ _ _ _ (by decide) (by decide) (by decide)).trans
              count)))
    have scale : BitVec.ofNat 64 n <<< 3 = bitCount n := by
      rw [Discv5.StoreBE.initial_count]
      have small : n < 2^64 := by have := lengthBytes_bound (inputValue initial); omega
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt small]
    apply uniform_linear entry ctx4 18 (base + 54#64) (base + 58#64) .x7 (bitCount n) rfl (by decide)
      (advance_pc _ _ _ _) rfl (add_offset base 54 4) rfl rfl
    intro d
    rw [← scale]
    exact scale_shift (d.atState u) _ x6
  have nonzero : n ≠ 0 := by have := lengthBytes_positive (inputValue initial) (Nat.le_of_not_gt large); omega
  have startPC : s5.regs.get? .PC = some (if n = 0 then base + 74#64 else base + 58#64) := by
    rw [if_neg nonzero]
    exact advance_pc _ _ _ _
  have startPtr : s5.regs.get? .x10 = some (addr + 1#64) :=
    (advance_other _ _ _ _ _ (by decide) (by decide) (by decide)).trans
      (advance_written _ _ _ _ (by decide))
  obtain ⟨t, tail, ret, value⟩ := write_loop entry ctx5 1 n (lengthBytes_bound _)
    (by rw [size]; omega) startPC (advance_written _ _ _ _ (by decide)) startPtr
  exact ⟨t, e2.trans (e3.trans (e4.trans (e5.trans tail))), ret,
    by simpa [size, Nat.add_comm 1 n] using value⟩

private theorem short_after_store {layout : Placement} {initial s : Machine} {base : Address}
    (entry : Entry layout initial base) (ctx : Context layout base initial s)
    (inc ret : Fin 25) (indices : (inc = 3 ∧ ret = 4) ∨ (inc = 8 ∧ ret = 9))
    (pc : s.regs.get? .PC = some (base + BitVec.ofNat 64 (siteAt inc).offset))
    (ptr : s.regs.get? .x10 = some (pointer initial)) :
    ∃ t, Spine layout base initial s [event base inc, event base ret] t ∧
      t.regs.get? .PC = some (link initial) ∧ t.regs.get? .x10 = some (pointer initial + 1#64) := by
  let addr := base + BitVec.ofNat 64 (siteAt inc).offset
  let next := base + BitVec.ofNat 64 (siteAt ret).offset
  let value := pointer initial + 1#64
  let u := advance s next .x10 value
  have nextEq : addr + BitVec.ofNat 64 (siteAt inc).encoding.width = next := by
    rcases indices with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact add_offset base 10 2
    · exact add_offset base 26 2
  have obs : observe addr (siteAt inc) (pointer s) (storeValue s (siteAt inc)) =
      observe addr (siteAt inc) 0 0 := by rcases indices with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rfl
  have noWrite : (observe addr (siteAt inc) 0 0).write = none := by
    rcases indices with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rfl
  have i : (siteAt inc).scalar = .ITYPE (1, .Regidx 10, .Regidx 10, .ADDI) := by
    rcases indices with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rfl
  have run : Spine layout base initial s [event base inc] u := by
    apply uniform_linear entry ctx inc addr next .x10 value rfl (by decide) pc rfl nextEq obs noWrite
    rw [i]
    intro d
    exact increment_pointer _ _ ((read_put_other _ _ _ _ (by decide)).trans ptr)
  have retIndex : ret = 4 ∨ ret = 9 ∨ ret = 24 := by
    rcases indices with ⟨_, rfl⟩ | ⟨_, rfl⟩
    · exact .inl rfl
    · exact .inr (.inl rfl)
  obtain ⟨t, rest, retPC, out⟩ := return_at (s := u) entry (advance_context ctx next .x10 value rfl)
    ret retIndex (advance_pc _ _ _ _)
  exact ⟨t, run.trans rest, retPC, out.trans (advance_written _ _ _ _ (by decide))⟩

private theorem first_writable {layout : Placement} {s : Machine} {base : Address}
    (entry : Entry layout s base) : (output s).Contains (pointer s) := by
  have h := in_region (r := output s) entry.outputExtent 0 (by change 0 < (result s).length; simp [result, reference])
  simpa [output] using h

private theorem zero_path {layout : Placement} {initial s : Machine} {base : Address}
    (entry : Entry layout initial base) (ctx : Context layout base initial s)
    (pc : s.regs.get? .PC = some (base + 2#64))
    (ptr : s.regs.get? .x10 = some (pointer initial)) (zero : inputValue initial = 0#64) :
    ∃ t, Spine layout base initial s
      [event base 1, event base 2 (pointer initial) (prefixByte (inputValue initial)),
        event base 3, event base 4] t ∧ t.regs.get? .PC = some (link initial) ∧
      t.regs.get? .x10 = some (pointer initial + 1#64) := by
  let addr := pointer initial
  let byte := prefixByte (inputValue initial)
  have byteEq : byte = (128#64).truncate 8 := if_pos zero
  let u := advance s (base + 6#64) .x5 128#64
  have ctxU := advance_context ctx (base + 6#64) .x5 128#64 rfl
  have r1 : Spine layout base initial s [event base 1] u := by
    apply uniform_linear entry ctx 1 (base + 2#64) (base + 6#64) .x5 128#64 rfl (by decide)
      pc rfl (add_offset base 2 4) rfl rfl
    intro d
    exact limit _
  have ptrU : u.regs.get? .x10 = some addr :=
    (advance_other _ _ _ _ _ (by decide) (by decide) (by decide)).trans ptr
  let v := storePost layout u (base + 10#64) addr byte
  have inside := first_writable entry
  have r2 : Spine layout base initial u [event base 2 addr byte] v := by
    let before := put u .nextPC (base + 10#64)
    have env := ctxU.keep (update_keeps u .nextPC (base + 10#64) rfl) rfl
    have known : u.regs.get? .x5 = some 128#64 := advance_written _ _ _ _ (by decide)
    have addrEq : pointer u = addr := by simp [pointer, ptrU]
    have stored : storeValue u (siteAt 2) = byte := by
      change ((u.regs.get? .x5).getD 0).truncate 8 = _
      rw [known, byteEq]
      rfl
    apply uniform_store_step entry ctxU 2 (base + 6#64) (base + 10#64) addr byte
      (advance_pc _ _ _ _) rfl (add_offset base 6 4) addrEq stored rfl inside
    intro d
    have same := d.stable before env
    have grant := entry.platform.storeRAM (d.atState before) same.kept same.machine addr inside
    rw [byteEq]
    exact store_128 grant ((read_put_other _ _ _ _ (by decide)).trans ptrU)
      ((read_put_other _ _ _ _ (by decide)).trans known)
  obtain ⟨t, tail, donePC, out⟩ := short_after_store (s := v) entry
    (store_context entry ctxU (base + 10#64) addr byte inside) 3 4 (.inl ⟨rfl, rfl⟩)
    (store_pc _ _ _ _ _) ((storeOther _ _ _ _ _ _ (by decide) (by decide)).trans ptrU)
  exact ⟨t, r1.trans (r2.trans tail), donePC, out⟩

private theorem literal_path {layout : Placement} {initial s : Machine} {base : Address}
    (entry : Entry layout initial base) (ctx : Context layout base initial s)
    (pc : s.regs.get? .PC = some (base + 22#64))
    (ptr : s.regs.get? .x10 = some (pointer initial))
    (nz : inputValue initial ≠ 0#64) (small : (inputValue initial).toNat < 128) :
    ∃ t, Spine layout base initial s
      [event base 7 (pointer initial) (prefixByte (inputValue initial)), event base 8, event base 9] t ∧
      t.regs.get? .PC = some (link initial) ∧ t.regs.get? .x10 = some (pointer initial + 1#64) := by
  let addr := pointer initial
  let byte := prefixByte (inputValue initial)
  have byteEq : byte = (inputValue initial).truncate 8 := by simp [byte, prefixByte, nz, small]
  let u := storePost layout s (base + 26#64) addr byte
  have inside := first_writable entry
  have r1 : Spine layout base initial s [event base 7 addr byte] u := by
    let before := put s .nextPC (base + 26#64)
    have env := ctx.keep (update_keeps s .nextPC (base + 26#64) rfl) rfl
    have known := (ctx.kept.protectedRegisters .x11 rfl).trans entry.lengthValue
    have addrEq : pointer s = addr := by simp [pointer, ptr, addr]
    have stored : storeValue s (siteAt 7) = byte := by
      change ((s.regs.get? .x11).getD 0).truncate 8 = _
      rw [known, byteEq]
      rfl
    apply uniform_store_step entry ctx 7 (base + 22#64) (base + 26#64) addr byte
      pc rfl (add_offset base 22 4) addrEq stored rfl inside
    intro d
    have same := d.stable before env
    have grant := entry.platform.storeRAM (d.atState before) same.kept same.machine addr inside
    rw [byteEq]
    exact store_input grant ((read_put_other _ _ _ _ (by decide)).trans ptr)
      ((read_put_other _ _ _ _ (by decide)).trans known)
  obtain ⟨t, tail, donePC, out⟩ := short_after_store (s := u) entry
    (store_context entry ctx (base + 26#64) addr byte inside) 8 9 (.inr ⟨rfl, rfl⟩)
    (store_pc _ _ _ _ _) ((storeOther _ _ _ _ _ _ (by decide) (by decide)).trans ptr)
  exact ⟨t, r1.trans tail, donePC, out⟩

theorem uniform_replay {layout : Placement} {s : Machine} {base : Address} (entry : Entry layout s base) :
    ∃ t, Spine layout base s s (callTrace s base) t ∧ t.regs.get? .PC = some (link s) ∧
      t.regs.get? .x10 = some (pointer s + BitVec.ofNat 64 (output s).size) := by
  obtain ⟨u, first, frame, pc, ptr⟩ := input_branch entry
  have shortSize (small : (inputValue s).toNat < 128) : (output s).size = 1 := by
    change (reference (inputValue s)).length = _
    rw [reference_length, if_pos small]
  by_cases zero : inputValue s = 0#64
  · have small : (inputValue s).toNat < 128 := by rw [zero]; decide
    obtain ⟨t, tail, ret, value⟩ := zero_path entry frame (by simpa [zero] using pc) ptr zero
    exact ⟨t, by simpa only [callTrace, if_pos zero] using first.trans tail, ret, by simpa [shortSize small] using value⟩
  · obtain ⟨v, cmp, frameV, pcV, ptrV⟩ := compare_branch entry frame (by simpa [zero] using pc) ptr
    by_cases small : (inputValue s).toNat < 128
    · obtain ⟨t, tail, ret, value⟩ := literal_path entry frameV (by simpa [small] using pcV) ptrV zero small
      exact ⟨t, by simpa only [callTrace, if_neg zero, if_pos small] using first.trans (cmp.trans tail), ret,
        by simpa [shortSize small] using value⟩
    · obtain ⟨w, count, frameW, pcW, n, ptrW, _⟩ := long_start entry frameV (by simpa [small] using pcV) small
      obtain ⟨t, tail, ret, value⟩ := long_finish entry frameW pcW n (ptrW.trans ptrV) small
      exact ⟨t, by simpa only [callTrace, if_neg zero, if_neg small, List.append_assoc] using
        first.trans (cmp.trans (count.trans tail)), ret, value⟩

end Scheduled

theorem replay {layout : Placement} {s : Machine} {base : Address} (entry : Entry layout s base) :
    ∃ t, Retires layout base s (callTrace s base) t ∧ t.regs.get? .PC = some (link s) ∧
      t.regs.get? .x10 = some (pointer s + BitVec.ofNat 64 (output s).size) := by
  obtain ⟨t, run, ret, value⟩ := Scheduled.uniform_replay entry
  exact ⟨t, run.serial, ret, value⟩

end Discv5.RLPUInt.RISCV64
