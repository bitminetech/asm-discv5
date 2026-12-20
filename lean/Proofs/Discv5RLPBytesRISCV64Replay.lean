import Proofs.Discv5RLPBytesRISCV64Execute

set_option linter.unusedSimpArgs false

namespace Discv5.RLPBytes.RISCV64

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1 Discv5.Baseline Discv5.RISCV64.LinuxRAM
open Discv5.StoreBE.RISCV64 (patchRAM)
open Discv5.Copy.RISCV64 (Placement codeView virtualMemory outputMemory run_load_byte run_store_byte run_branch)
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
  inputStable : ∀ a, (input initial).Contains a → virtualMemory layout before a = virtualMemory layout initial a

theorem Context.refl {layout : Placement} {base : Address} {s : Machine} (entry : Entry layout s base) :
    Context layout base s s := ⟨Kept.refl _, RAMFrame.refl _ _, entry.loaded, fun _ _ => rfl⟩

private theorem Context.keep {layout : Placement} {base : Address} {initial a b : Machine}
    (ctx : Context layout base initial a) (known : Kept a b) (mem : b.mem = a.mem) :
    Context layout base initial b :=
  ⟨ctx.kept.trans known, ctx.machine.trans (RAMFrame.same mem),
    by unfold CodeLoaded virtualMemory at *; rw [mem]; exact ctx.code,
    fun a hit => by unfold virtualMemory; rw [mem]; exact ctx.inputStable a hit⟩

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

/-- A successful step never removes an existing Sail register. Keep this
    fact alongside the concrete retirement witness for callers that resume. -/
def Retains (s t : Machine) : Prop :=
  ∀ q, (s.regs.get? q).isSome = true → (t.regs.get? q).isSome = true

theorem Retains.trans {s t u : Machine} (a : Retains s t) (b : Retains t u) :
    Retains s u := fun q h => b q (a q h)

private theorem retains_put (s : Machine) (r : Register) (v : RegisterType r) :
    Retains s (put s r v) := by
  intro q has
  by_cases eq : q = r
  · subst q
    rw [read_put]
    rfl
  rw [read_put_other _ _ _ _ eq]
  exact has

private theorem retains_advance (s : Machine) (next : Address) (r : Register) (v : RegisterType r) :
    Retains s (advance s next r v) :=
  (retains_put s .nextPC next).trans ((retains_put _ r v).trans (retains_put _ .PC next))

private theorem retains_branch (s : Machine) (fall target : Address) (take : Bool) :
    Retains s (branched s fall target take) := by
  cases take
  · exact (retains_put s .nextPC fall).trans (retains_put _ .PC fall)
  · exact (retains_put s .nextPC fall).trans ((retains_put _ .nextPC target).trans (retains_put _ .PC target))

structure RegisterRun (layout : Placement) (base : Address) (s : Machine) (xs : List Access) (t : Machine) : Prop where
  retires : Retires layout base s xs t
  present : Retains s t

theorem RegisterRun.done {layout : Placement} {base : Address} (s : Machine) :
    RegisterRun layout base s [] s := ⟨.done s,fun _ h => h⟩

theorem RegisterRun.trans {layout : Placement} {base : Address} {s t u : Machine} {xs ys : List Access}
    (a : RegisterRun layout base s xs t) (b : RegisterRun layout base t ys u) :
    RegisterRun layout base s (xs ++ ys) u := ⟨a.retires.trans b.retires,a.present.trans b.present⟩

private theorem record {layout : Placement} {initial before after : Machine} {base : Address}
    (entry : Entry layout initial base) (ctx : Context layout base initial before)
    (index : Fin 36) (pc : before.regs.get? .PC = some (base + BitVec.ofNat 64 (siteAt index).offset))
    {access : Access} (obs : observe (base + BitVec.ofNat 64 (siteAt index).offset) (siteAt index)
        (source before) (pointer before) (storeValue before (siteAt index)) = access)
    (retired : (retireDecoded (siteAt index).encoding.width (siteAt index).instr).run before =
      .ok true after) (kept : Kept before after)
    (memory : after.mem = (applyWrite layout before access).mem) (present : Retains before after) :
    RegisterRun layout base before [access] after := by
  have member := site_member index
  obtain ⟨compressed, pads⟩ := entry.platform.profile before ctx.kept
  rw [← obs] at memory ⊢
  exact ⟨.next _ member pc (actual_fetch entry member ctx.kept ctx.machine ctx.code pc)
    (decoded_with_extensions before compressed pads member) retired kept memory (.done _),present⟩

private theorem linear {layout : Placement} {initial s : Machine} {base : Address}
    (entry : Entry layout initial base) (ctx : Context layout base initial s)
    (index : Fin 36) (pc next : Address) (r : Register) (value : RegisterType r)
    (allowed : WritableRegister r = true) (notNext : .nextPC ≠ r)
    (atPC : s.regs.get? .PC = some pc) (sitePC : pc = base + BitVec.ofNat 64 (siteAt index).offset)
    (increment : pc + BitVec.ofNat 64 (siteAt index).encoding.width = next)
    (known : observe pc (siteAt index) (source s) (pointer s) (storeValue s (siteAt index)) =
      observe pc (siteAt index) 0 0 0)
    (noOutput : (observe pc (siteAt index) 0 0 0).write = none)
    (execute : (executeScalar (siteAt index).scalar).run (put s .nextPC next) =
      .ok (.Retire_Success ()) (put (put s .nextPC next) r value)) :
    RegisterRun layout base s [event base index] (advance s next r value) := by
  have one : (retireDecoded (siteAt index).encoding.width (siteAt index).instr).run s =
      .ok true (advance s next r value) :=
    retire_site (site_member index) pc next atPC (increment ▸ execute)
      ((read_put_other _ _ _ _ notNext).trans (read_put _ _ _))
  refine record entry ctx index (sitePC ▸ atPC) ?_ one (advance_frame s next r value allowed) ?_ (retains_advance _ _ _ _)
  · simpa only [event, ← sitePC] using known
  · unfold event applyWrite
    rw [← sitePC, noOutput]
    rfl

private theorem branch_step {layout : Placement} {initial s : Machine} {base : Address}
    (entry : Entry layout initial base) (ctx : Context layout base initial s)
    (index : Fin 36) (pc fall target : Address) (take : Bool)
    (atPC : s.regs.get? .PC = some pc) (sitePC : pc = base + BitVec.ofNat 64 (siteAt index).offset)
    (increment : pc + BitVec.ofNat 64 (siteAt index).encoding.width = fall)
    (obs : observe pc (siteAt index) (source s) (pointer s) (storeValue s (siteAt index)) = observe pc (siteAt index) 0 0 0)
    (noOutput : (observe pc (siteAt index) 0 0 0).write = none)
    (execute : (executeScalar (siteAt index).scalar).run (put s .nextPC fall) =
      .ok (.Retire_Success ()) (if take then put (put s .nextPC fall) .nextPC target else put s .nextPC fall)) :
    RegisterRun layout base s [event base index] (branched s fall target take) := by
  have one : (retireDecoded (siteAt index).encoding.width (siteAt index).instr).run s =
      .ok true (branched s fall target take) := by
    cases take with
    | false => exact retire_site (site_member index) pc fall atPC (increment ▸ execute) (read_put _ _ _)
    | true => exact retire_site (site_member index) pc target atPC (increment ▸ execute) (read_put _ _ _)
  refine record entry ctx index (sitePC ▸ atPC) ?_ one (branch_frame s fall target take) ?_ (retains_branch _ _ _ _)
  · simpa only [event, ← sitePC] using obs
  · unfold event applyWrite
    rw [← sitePC, noOutput]
    cases take <;> rfl

private theorem add_offset (base : Address) (a b : Nat) :
    base + BitVec.ofNat 64 a + BitVec.ofNat 64 b = base + BitVec.ofNat 64 (a + b) := by
  rw [BitVec.add_assoc, BitVec.ofNat_add]

private theorem insn_target {layout : Placement} {initial : Machine} {base : Address}
    (entry : Entry layout initial base) (off : Nat) (small : off < 112) (even : off % 2 = 0) :
    Sail.BitVec.access (base + BitVec.ofNat 64 off) 0 = 0#1 := by
  have bound := entry.codeExtent
  change base.toNat + 112 ≤ 2^64 at bound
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
    (byte : BitVec 8) (inside : (output layout initial).Contains addr) :
    Context layout base initial (storePost layout s pc addr byte) := by
  have ordinary := entry.platform.outputOrdinary _ inside
  let before := put s .nextPC pc
  let patch := patchRAM before (layout.physical addr) byte
  let after := storePost layout s pc addr byte
  have preserve := ctx.kept.trans
    ((update_keeps s .nextPC pc rfl).trans ((patch_keeps before _ byte).trans (update_keeps patch .PC pc rfl)))
  have ram : RAMFrame layout.ordinary s after :=
    RAMFrame.insert (s := s) ordinary byte
  have stable (a : Address) (diff : layout.physical a ≠ layout.physical addr) :
      virtualMemory layout after a = virtualMemory layout s a := by
    have n : (layout.physical a).toNat ≠ (layout.physical addr).toNat :=
      fun h => diff (BitVec.eq_of_toNat_eq h)
    change ((s.mem.insert (layout.physical addr).toNat byte)[(layout.physical a).toNat]?).getD 0#8 = _
    rw [Std.ExtHashMap.getElem?_insert]
    simp [n, Ne.symm n, virtualMemory]
  refine ⟨preserve, ctx.machine.trans ram, ?_, ?_⟩
  · intro i hi
    have small : i < 112 := by have len : Image.riscv64Bytes.length = 110 := rfl; omega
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
  · intro a belongs
    exact (stable a (entry.platform.separateSource a addr belongs inside)).trans (ctx.inputStable a belongs)

private theorem store_step {layout : Placement} {base : Address} {initial s : Machine}
    (entry : Entry layout initial base) (ctx : Context layout base initial s)
    (index : Fin 36) (pc next addr : Address) (value : BitVec 8)
    (atPC : s.regs.get? .PC = some pc) (sitePC : pc = base + BitVec.ofNat 64 (siteAt index).offset)
    (increment : pc + BitVec.ofNat 64 (siteAt index).encoding.width = next)
    (ptr : pointer s = addr) (byte : storeValue s (siteAt index) = value)
    (noRead : (observe pc (siteAt index) (source s) addr value).read = (observe pc (siteAt index) addr addr value).read)
    (observation : (observe pc (siteAt index) addr addr value).write = some (addr, value))
    (exec : (executeScalar (siteAt index).scalar).run (put s .nextPC next) =
      .ok (.Retire_Success ()) (patchRAM (put s .nextPC next) (layout.physical addr) value)) :
    RegisterRun layout base s [event base index addr value] (storePost layout s next addr value) := by
  have one : (retireDecoded (siteAt index).encoding.width (siteAt index).instr).run s =
      .ok true (storePost layout s next addr value) :=
    retire_site (site_member index) pc next atPC (increment ▸ exec) (read_put _ _ _)
  refine record entry ctx index (sitePC ▸ atPC) ?_ one ?_ ?_ ?_
  · simp only [event, ← sitePC, ptr, byte]
    have readEq := noRead
    simp only [observe] at readEq ⊢
    rw [readEq]
  · exact (update_keeps s .nextPC next rfl).trans
      ((patch_keeps _ _ value).trans (update_keeps _ .PC next rfl))
  · unfold applyWrite event
    rw [← sitePC, observation]
    rfl
  · have patch : Retains (put s .nextPC next)
        (patchRAM (put s .nextPC next) (layout.physical addr) value) := fun _ h => h
    exact (retains_put s .nextPC next).trans (patch.trans (retains_put _ .PC next))

namespace Scheduled

/-- A memory edit preserves the byte encoder's executable context and commutes
    with each store in its exclusive output range. -/
structure Edit (p : Placement) (base : Address) (initial : Machine) where
  update : Std.ExtHashMap Nat (BitVec 8) → Std.ExtHashMap Nat (BitVec 8)
  stable : ∀ s, Context p base initial s → Context p base initial {s with mem := update s.mem}
  commute : ∀ m addr byte, (output p initial).Contains addr →
    update (m.insert (p.physical addr).toNat byte) = (update m).insert (p.physical addr).toNat byte

def Edit.atState {p : Placement} {base : Address} {initial : Machine}
    (d : Edit p base initial) (s : Machine) : Machine := {s with mem := d.update s.mem}

inductive Spine (p : Placement) (base : Address) (initial : Machine) :
    Machine → List Access → Machine → Prop where
  | done (s) : Spine p base initial s [] s
  | one {s t ev} (step : ∀ d : Edit p base initial,
      RegisterRun p base (d.atState s) [ev] (d.atState t)) : Spine p base initial s [ev] t
  | trans {s t u a b} (first : Spine p base initial s a t)
      (second : Spine p base initial t b u) : Spine p base initial s (a ++ b) u

theorem Spine.serial {p : Placement} {base : Address} {initial s t : Machine} {events : List Access}
    (h : Spine p base initial s events t) : RegisterRun p base s events t := by
  induction h with
  | done => exact .done _
  | one step => exact step ⟨id, fun _ h => h, fun _ _ _ _ => rfl⟩
  | trans _ _ a b => exact a.trans b

end Scheduled
open Scheduled

private theorem uniform_linear {layout : Placement} {initial s : Machine} {base : Address}
    (entry : Entry layout initial base) (ctx : Context layout base initial s)
    (index : Fin 36) (pc next : Address) (r : Register) (value : RegisterType r)
    (allowed : WritableRegister r = true) (notNext : .nextPC ≠ r)
    (atPC : s.regs.get? .PC = some pc) (sitePC : pc = base + BitVec.ofNat 64 (siteAt index).offset)
    (increment : pc + BitVec.ofNat 64 (siteAt index).encoding.width = next)
    (known : observe pc (siteAt index) (source s) (pointer s) (storeValue s (siteAt index)) =
      observe pc (siteAt index) 0 0 0)
    (noOutput : (observe pc (siteAt index) 0 0 0).write = none)
    (execute : ∀ d : Edit layout base initial, (executeScalar (siteAt index).scalar).run (put (d.atState s) .nextPC next) =
      .ok (.Retire_Success ()) (put (put (d.atState s) .nextPC next) r value)) :
    Spine layout base initial s [event base index] (advance s next r value) := by
  apply Spine.one
  intro d
  exact linear entry (d.stable _ ctx) index pc next r value allowed notNext atPC sitePC
    increment known noOutput (execute d)

private theorem uniform_branch_step {layout : Placement} {initial s : Machine} {base : Address}
    (entry : Entry layout initial base) (ctx : Context layout base initial s)
    (index : Fin 36) (pc fall target : Address) (take : Bool)
    (atPC : s.regs.get? .PC = some pc) (sitePC : pc = base + BitVec.ofNat 64 (siteAt index).offset)
    (increment : pc + BitVec.ofNat 64 (siteAt index).encoding.width = fall)
    (obs : observe pc (siteAt index) (source s) (pointer s) (storeValue s (siteAt index)) = observe pc (siteAt index) 0 0 0)
    (noOutput : (observe pc (siteAt index) 0 0 0).write = none)
    (execute : ∀ d : Edit layout base initial, (executeScalar (siteAt index).scalar).run (put (d.atState s) .nextPC fall) =
      .ok (.Retire_Success ()) (if take then put (put (d.atState s) .nextPC fall) .nextPC target else put (d.atState s) .nextPC fall)) :
    Spine layout base initial s [event base index] (branched s fall target take) := by
  apply Spine.one
  intro d
  have eq : d.atState (branched s fall target take) = branched (d.atState s) fall target take := by
    cases take <;> rfl
  rw [eq]
  exact branch_step entry (d.stable _ ctx) index pc fall target take atPC sitePC
    increment obs noOutput (execute d)

private theorem uniform_store_step {layout : Placement} {base : Address} {initial s : Machine}
    (entry : Entry layout initial base) (ctx : Context layout base initial s)
    (index : Fin 36) (pc next addr : Address) (value : BitVec 8)
    (atPC : s.regs.get? .PC = some pc) (sitePC : pc = base + BitVec.ofNat 64 (siteAt index).offset)
    (increment : pc + BitVec.ofNat 64 (siteAt index).encoding.width = next)
    (ptr : pointer s = addr) (byte : storeValue s (siteAt index) = value)
    (noRead : (observe pc (siteAt index) (source s) addr value).read = (observe pc (siteAt index) addr addr value).read)
    (observation : (observe pc (siteAt index) addr addr value).write = some (addr, value))
    (inside : (output layout initial).Contains addr)
    (exec : ∀ d : Edit layout base initial, (executeScalar (siteAt index).scalar).run (put (d.atState s) .nextPC next) =
      .ok (.Retire_Success ()) (patchRAM (put (d.atState s) .nextPC next) (layout.physical addr) value)) :
    Spine layout base initial s [event base index addr value] (storePost layout s next addr value) := by
  apply Spine.one
  intro d
  have eq : d.atState (storePost layout s next addr value) =
      storePost layout (d.atState s) next addr value := by
    unfold Edit.atState storePost put patchRAM
    simp only [d.commute _ _ _ inside]
  rw [eq]
  exact store_step entry (d.stable _ ctx) index pc next addr value atPC sitePC
    increment ptr byte noRead observation (exec d)

private theorem return_at {layout : Placement} {initial s : Machine} {base : Address}
    (entry : Entry layout initial base) (ctx : Context layout base initial s)
    (index : Fin 36) (atIndex : index = 7 ∨ index = 35)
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
  have obs : observe address (siteAt index) (source s) (pointer s) (storeValue s (siteAt index)) =
      observe address (siteAt index) 0 0 0 := by rcases atIndex with rfl | rfl <;> rfl
  have noWrite : (observe address (siteAt index) 0 0 0).write = none := by
    rcases atIndex with rfl | rfl <;> rfl
  have run : Spine layout base initial s [event base index] t := by
    apply uniform_branch_step entry ctx index address fall dest true pc rfl rfl obs noWrite
    rw [instruction]
    intro d
    obtain ⟨compressed, pads⟩ := entry.platform.profile (d.atState before)
      ⟨live.protectedRegisters,live.tags,live.effects,live.counter,live.choice⟩
    exact run_link_return (d.atState before) dest fall linkReg (read_put _ _ _) aligned compressed pads
  exact ⟨t, run, branch_pc _ _ _ _, branch_other _ _ _ _ _ (by decide) (by decide)⟩

private theorem nonzero_at {layout : Placement} {initial s : Machine} {base : Address}
    (entry : Entry layout initial base) (ctx : Context layout base initial s)
    (index : Fin 36) (offset : BitVec 13) (loc fall target : Nat) (targetSmall : target < 112)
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
    (pc : s.regs.get? .PC = some (base + 50#64))
    (r7 : s.regs.get? .x7 = some word) (r6 : s.regs.get? .x6 = some (BitVec.ofNat 64 n)) :
    ∃ t, Spine layout base initial s [event base 16, event base 17, event base 18] t ∧ Context layout base initial t ∧
      t.regs.get? .PC = some (if word >>> 8 = 0#64 then base + 60#64 else base + 50#64) ∧
      t.regs.get? .x7 = some (word >>> 8) ∧ t.regs.get? .x6 = some (BitVec.ofNat 64 (n + 1)) ∧
      t.regs.get? .x10 = s.regs.get? .x10 ∧ (∀ r, r = Register.x12 ∨ r = Register.x11 → t.regs.get? r = s.regs.get? r) := by
  let count := BitVec.ofNat 64 (n + 1)
  let rem := word >>> 8
  let s1 := advance s (base + 52#64) .x6 count
  have ctx1 := advance_context ctx (base + 52#64) .x6 count rfl
  have e1 : Spine layout base initial s [event base 16] s1 := by
    apply uniform_linear entry ctx 16 (base + 50#64) (base + 52#64) .x6 count rfl (by decide)
      pc rfl (add_offset base 50 2) rfl rfl
    intro d
    rw [show count = BitVec.ofNat 64 n + 1#64 from BitVec.ofNat_add n 1]
    exact increment_count _ _ ((read_put_other s .nextPC .x6 (base + 52#64) (by decide)).trans r6)
  let s2 := advance s1 (base + 56#64) .x7 rem
  have ctx2 := advance_context ctx1 (base + 56#64) .x7 rem rfl
  have e2 : Spine layout base initial s1 [event base 17] s2 := by
    apply uniform_linear entry ctx1 17 (base + 52#64) (base + 56#64) .x7 rem rfl (by decide)
      (advance_pc _ _ _ _) rfl (add_offset base 52 4) rfl rfl
    intro d
    exact count_shift _ _ ((read_put_other s1 .nextPC .x7 (base + 56#64) (by decide)).trans
      ((advance_other _ _ _ _ _ (by decide) (by decide) (by decide)).trans r7))
  let take := decide (rem ≠ 0#64)
  let t := branched s2 (base + 60#64) (base + 50#64) take
  have remReg : s2.regs.get? .x7 = some rem := advance_written _ _ _ _ (by decide)
  have e3 : Spine layout base initial s2 [event base 18] t :=
    nonzero_at entry ctx2 18 (-6) 56 60 50 (by decide) (by decide) rfl rfl rfl rfl rfl
      (advance_pc _ _ _ _) rem remReg
  refine ⟨t, e1.trans (e2.trans e3), branch_context ctx2 _ _ _, ?_, ?_, ?_, ?_, ?_⟩
  · have observed := branch_pc s2 (base + 60#64) (base + 50#64) take
    by_cases hz : word >>> 8 = 0#64 <;> simpa [take, t, rem, hz] using observed
  · exact (branch_other _ _ _ _ _ (by decide) (by decide)).trans remReg
  · exact (branch_other _ _ _ _ _ (by decide) (by decide)).trans
      ((advance_other _ _ _ _ _ (by decide) (by decide) (by decide)).trans (advance_written _ _ _ _ (by decide)))
  · exact (branch_other _ _ _ _ _ (by decide) (by decide)).trans
      ((advance_other _ _ _ _ _ (by decide) (by decide) (by decide)).trans
        (advance_other _ _ _ _ _ (by decide) (by decide) (by decide)))
  · intro r h
    rcases h with rfl | rfl <;>
      exact (branch_other _ _ _ _ _ (by decide) (by decide)).trans
      ((advance_other _ _ _ _ _ (by decide) (by decide) (by decide)).trans
        (advance_other _ _ _ _ _ (by decide) (by decide) (by decide)))

private theorem count_loop {layout : Placement} {initial s : Machine} {base : Address}
    (entry : Entry layout initial base) (ctx : Context layout base initial s)
    (word : BitVec 64) (acc n : Nat) (size : lengthBytes word = n)
    (pc : s.regs.get? .PC = some (if n = 0 then base + 60#64 else base + 50#64))
    (r7 : s.regs.get? .x7 = some word) (r6 : s.regs.get? .x6 = some (BitVec.ofNat 64 acc)) :
    ∃ t, Spine layout base initial s (countTrace base n) t ∧ Context layout base initial t ∧
      t.regs.get? .PC = some (base + 60#64) ∧ t.regs.get? .x6 = some (BitVec.ofNat 64 (acc + n)) ∧
      t.regs.get? .x10 = s.regs.get? .x10 ∧ (∀ r, r = Register.x12 ∨ r = Register.x11 → t.regs.get? r = s.regs.get? r) := by
  induction n generalizing s word acc with
  | zero => exact ⟨s, .done s, ctx, pc, r6, rfl, fun _ _ => rfl⟩
  | succ n ih =>
    have start : s.regs.get? .PC = some (base + 50#64) := by simpa using pc
    obtain ⟨u, first, uctx, upc, wordReg, countReg, ptr, tagReg⟩ := count_round entry ctx word acc start r7 r6
    have rem : lengthBytes (word >>> 8) = n := by rw [lengthBytes_shift, size]; omega
    have nextPC : u.regs.get? .PC = some (if n = 0 then base + 60#64 else base + 50#64) := by
      by_cases z : n = 0
      · have h := (lengthBytes_zero (word >>> 8)).mp (rem.trans z)
        simpa [z, h] using upc
      · have h : word >>> 8 ≠ 0#64 := fun eq => z (rem.symm.trans ((lengthBytes_zero _).mpr eq))
        simpa [z, h] using upc
    obtain ⟨t, tail, frame, finish, answer, finalPtr, finalTag⟩ :=
      ih uctx (word >>> 8) (acc + 1) rem nextPC wordReg countReg
    exact ⟨t, first.trans tail, frame, finish, by simpa [Nat.add_assoc, Nat.add_comm 1 n] using answer,
      finalPtr.trans ptr, fun r hr => (finalTag r hr).trans (tagReg r hr)⟩

private theorem long_start {layout : Placement} {initial s : Machine} {base : Address}
    (entry : Entry layout initial base) (ctx : Context layout base initial s)
    (pc : s.regs.get? .PC = some (base + 46#64))
    (atLen : s.regs.get? .x12 = some (inputValue initial)) (large : ¬ (inputValue initial).toNat ≤ 55) :
    ∃ t, Spine layout base initial s ([event base 14, event base 15] ++
      countTrace base (lengthBytes (inputValue initial))) t ∧ Context layout base initial t ∧
      t.regs.get? .PC = some (base + 60#64) ∧
      t.regs.get? .x6 = some (BitVec.ofNat 64 (lengthBytes (inputValue initial))) ∧
      t.regs.get? .x10 = s.regs.get? .x10 ∧ (∀ r, r = Register.x12 ∨ r = Register.x11 → t.regs.get? r = s.regs.get? r) := by
  let value := inputValue initial
  let s1 := advance s (base + 48#64) .x7 value
  have ctx1 := advance_context ctx (base + 48#64) .x7 value rfl
  have e1 : Spine layout base initial s [event base 14] s1 := by
    let before := put s .nextPC (base + 48#64)
    have known := read_put_other s .nextPC .x12 (base + 48#64) (by decide)
    apply uniform_linear entry ctx 14 (base + 46#64) (base + 48#64) .x7 value rfl (by decide)
      pc rfl (add_offset base 46 2) rfl rfl
    intro d
    exact move_length (d.atState before) value (known.trans atLen)
  let s2 := advance s1 (base + 50#64) .x6 0#64
  have ctx2 := advance_context ctx1 (base + 50#64) .x6 0#64 rfl
  have e2 : Spine layout base initial s1 [event base 15] s2 := by
    apply uniform_linear entry ctx1 15 (base + 48#64) (base + 50#64) .x6 0#64 rfl (by decide)
      (advance_pc _ _ _ _) rfl (add_offset base 48 2) rfl rfl
    intro d
    exact reset_count _
  have nonzero : lengthBytes value ≠ 0 := by
    have h : 0 < lengthBytes value := Discv5.RLPHeader.lengthBytes_positive value (Nat.lt_of_not_ge large)
    omega
  have startPC : s2.regs.get? .PC = some (if lengthBytes value = 0 then base + 60#64 else base + 50#64) := by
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
  · intro r hr
    have equal := tagReg r hr
    rcases hr with rfl | rfl <;>
      exact equal.trans ((advance_other _ _ _ _ _ (by decide) (by decide) (by decide)).trans
        (advance_other _ _ _ _ _ (by decide) (by decide) (by decide)))

private theorem write_round {layout : Placement} {initial s : Machine} {base : Address}
    (entry : Entry layout initial base) (ctx : Context layout base initial s) (n : Nat) (small : n < 8)
    (pc : s.regs.get? .PC = some (base + 74#64))
    (atLen : s.regs.get? .x12 = some (inputValue initial)) (counter : s.regs.get? .x7 = some (bitCount (n + 1)))
    (addr : Address) (pointerReg : s.regs.get? .x10 = some addr) (within : (output layout initial).Contains addr) :
    ∃ t, Spine layout base initial s
      [event base 23, event base 24, event base 25 addr (Discv5.StoreBE.byteAt (inputValue initial) n),
        event base 26, event base 27] t ∧ Context layout base initial t ∧
      t.regs.get? .PC = some (if n = 0 then base + 90#64 else base + 74#64) ∧
      t.regs.get? .x7 = some (bitCount n) ∧ t.regs.get? .x10 = some (addr + 1#64) ∧
      t.regs.get? .x12 = some (inputValue initial) ∧ t.regs.get? .x11 = s.regs.get? .x11 := by
  let next := bitCount n
  let word := inputValue initial
  let shifted := word >>> (next.toNat % 64)
  let byte := Discv5.StoreBE.byteAt word n
  have shiftByte : shifted.truncate 8 = byte := Discv5.StoreBE.shifted_byte _ _ small
  let s1 := advance s (base + 76#64) .x7 next
  have ctx1 := advance_context ctx (base + 76#64) .x7 next rfl
  have e1 : Spine layout base initial s [event base 23] s1 := by
    apply uniform_linear entry ctx 23 (base + 74#64) (base + 76#64) .x7 next rfl (by decide)
      pc rfl (add_offset base 74 2) rfl rfl
    intro d
    rw [show next = bitCount (n + 1) - 8#64 from (Discv5.StoreBE.decrement_count n).symm]
    exact decrement_shift _ _ ((read_put_other s .nextPC .x7 (base + 76#64) (by decide)).trans counter)
  let s2 := advance s1 (base + 80#64) .x28 shifted
  have ctx2 := advance_context ctx1 (base + 80#64) .x28 shifted rfl
  have e2 : Spine layout base initial s1 [event base 24] s2 := by
    let before := put s1 .nextPC (base + 80#64)
    have ctxBefore := ctx1.keep (update_keeps s1 .nextPC (base + 80#64) rfl) rfl
    have r11 : before.regs.get? .x12 = some word :=
      (read_put_other _ _ _ _ (by decide)).trans
        ((advance_other _ _ _ _ _ (by decide) (by decide) (by decide)).trans atLen)
    have r7 : before.regs.get? .x7 = some next :=
      (read_put_other _ _ _ _ (by decide)).trans (advance_written _ _ _ _ (by decide))
    apply uniform_linear entry ctx1 24 (base + 76#64) (base + 80#64) .x28 shifted rfl (by decide)
      (advance_pc _ _ _ _) rfl (add_offset base 76 4) rfl rfl
    intro d
    exact shift_length (d.atState before) next word r7 r11
  have ptr2 : s2.regs.get? .x10 = some addr :=
    (advance_other _ _ _ _ _ (by decide) (by decide) (by decide)).trans
      ((advance_other _ _ _ _ _ (by decide) (by decide) (by decide)).trans pointerReg)
  let s3 := storePost layout s2 (base + 84#64) addr byte
  have ctx3 := store_context entry ctx2 (base + 84#64) addr byte within
  have e3 : Spine layout base initial s2 [event base 25 addr byte] s3 := by
    let u := put s2 .nextPC (base + 84#64)
    have now := ctx2.keep (update_keeps s2 .nextPC (base + 84#64) rfl) rfl
    have x28 : u.regs.get? .x28 = some shifted :=
      (read_put_other _ _ _ _ (by decide)).trans (advance_written _ _ _ _ (by decide))
    have ptrEq : pointer s2 = addr := by change (s2.regs.get? .x10).getD 0 = _; rw [ptr2]; rfl
    have byteEq : storeValue s2 (siteAt 25) = byte := by
      change ((s2.regs.get? .x28).getD 0).truncate 8 = _
      rw [advance_written _ _ _ _ (by decide)]
      exact shiftByte
    apply uniform_store_step entry ctx2 25 (base + 80#64) (base + 84#64) addr byte
      (advance_pc _ _ _ _) rfl (add_offset base 80 4) ptrEq byteEq rfl rfl within
    intro d
    have same := d.stable u now
    have grant := entry.platform.storeRAM (d.atState u) same.kept same.machine addr within
    rw [← shiftByte]
    exact store_length_byte grant ((read_put_other _ _ _ _ (by decide)).trans ptr2) x28
  let s4 := advance s3 (base + 86#64) .x10 (addr + 1#64)
  have ctx4 := advance_context ctx3 (base + 86#64) .x10 (addr + 1#64) rfl
  have e4 : Spine layout base initial s3 [event base 26] s4 := by
    apply uniform_linear entry ctx3 26 (base + 84#64) (base + 86#64) .x10 (addr + 1#64) rfl (by decide)
      (store_pc _ _ _ _ _) rfl (add_offset base 84 2) rfl rfl
    intro d
    exact increment_pointer _ _ ((read_put_other _ _ _ _ (by decide)).trans
      ((storeOther _ _ _ _ _ _ (by decide) (by decide)).trans ptr2))
  have nextReg : s4.regs.get? .x7 = some next :=
    (advance_other _ _ _ _ _ (by decide) (by decide) (by decide)).trans
      ((storeOther _ _ _ _ _ _ (by decide) (by decide)).trans
        ((advance_other _ _ _ _ _ (by decide) (by decide) (by decide)).trans
          (advance_written _ _ _ _ (by decide))))
  let take := decide (next ≠ 0#64)
  let t := branched s4 (base + 90#64) (base + 74#64) take
  have e5 : Spine layout base initial s4 [event base 27] t :=
    nonzero_at entry ctx4 27 (-12) 86 90 74 (by decide) (by decide) rfl rfl rfl rfl rfl
      (advance_pc _ _ _ _) next nextReg
  refine ⟨t, e1.trans (e2.trans (e3.trans (e4.trans e5))), branch_context ctx4 _ _ _, ?_, ?_, ?_, ?_, ?_⟩
  · have observed := branch_pc s4 (base + 90#64) (base + 74#64) take
    have z : next = 0#64 ↔ n = 0 := Discv5.StoreBE.count_zero_iff n (by omega)
    by_cases h : n = 0
    · have zero := z.mpr h
      simpa [take, t, h, zero] using observed
    · have nz : next ≠ 0#64 := fun eq => h (z.mp eq)
      simpa [take, t, h, nz] using observed
  · exact (branch_other _ _ _ _ _ (by decide) (by decide)).trans nextReg
  · exact (branch_other _ _ _ _ _ (by decide) (by decide)).trans (advance_written _ _ _ _ (by decide))

  · exact (branch_other _ _ _ _ _ (by decide) (by decide)).trans
      ((advance_other _ _ _ _ _ (by decide) (by decide) (by decide)).trans
        ((storeOther _ _ _ _ _ _ (by decide) (by decide)).trans
          ((advance_other _ _ _ _ _ (by decide) (by decide) (by decide)).trans
            ((advance_other _ _ _ _ _ (by decide) (by decide) (by decide)).trans atLen))))
  · exact (branch_other _ _ _ _ _ (by decide) (by decide)).trans
      ((advance_other _ _ _ _ _ (by decide) (by decide) (by decide)).trans
        ((storeOther _ _ _ _ _ _ (by decide) (by decide)).trans
          ((advance_other _ _ _ _ _ (by decide) (by decide) (by decide)).trans
            (advance_other _ _ _ _ _ (by decide) (by decide) (by decide)))))

private theorem write_loop {layout : Placement} {initial s : Machine} {base : Address}
    (entry : Entry layout initial base) (ctx : Context layout base initial s) (i n : Nat) (bound : n ≤ 8)
    (fit : i + n ≤ (output layout initial).size)
    (pc : s.regs.get? .PC = some (if n = 0 then base + 90#64 else base + 74#64))
    (atLen : s.regs.get? .x12 = some (inputValue initial))
    (counter : s.regs.get? .x7 = some (bitCount n))
    (ptr : s.regs.get? .x10 = some (pointer initial + BitVec.ofNat 64 i)) :
    ∃ t, Spine layout base initial s (writeTrace base (inputValue initial) n (pointer initial + BitVec.ofNat 64 i)) t ∧
      Context layout base initial t ∧ t.regs.get? .PC = some (base + 90#64) ∧
      t.regs.get? .x12 = some (inputValue initial) ∧ t.regs.get? .x11 = s.regs.get? .x11 ∧
      t.regs.get? .x10 = some (pointer initial + BitVec.ofNat 64 (i + n)) := by
  induction n generalizing s i with
  | zero =>
    exact ⟨s, .done _, ctx, pc, atLen, rfl, by simpa using ptr⟩
  | succ n ih =>
    have start : s.regs.get? .PC = some (base + 74#64) := by simpa using pc
    have within : (output layout initial).Contains (pointer initial + BitVec.ofNat 64 i) :=
      in_region entry.outputExtent i (by omega)
    obtain ⟨u, first, context, nextPC, count, pointerReg, endLen, endSrc⟩ := write_round entry ctx n (by omega) start atLen counter _ ptr within
    have nextPtr : u.regs.get? .x10 = some (pointer initial + BitVec.ofNat 64 (i + 1)) := by
      rw [pointerReg, add_offset (pointer initial) i 1]
    obtain ⟨t, tail, last, ret, lastLen, lastSrc, value⟩ := ih context (i + 1) (by omega) (by omega) nextPC endLen count nextPtr
    rw [← add_offset (pointer initial) i 1] at tail
    refine ⟨t, first.trans tail, last, ret, lastLen, lastSrc.trans endSrc, ?_⟩
    simpa [Nat.add_assoc, Nat.add_comm 1 n] using value

private theorem load_step {layout : Placement} {initial s : Machine} {base : Address}
    (entry : Entry layout initial base) (ctx : Context layout base initial s)
    (index : Fin 36) (indices : index = 2 ∨ index = 29)
    (pc next addr : Address) (atPC : s.regs.get? .PC = some pc)
    (sitePC : pc = base + BitVec.ofNat 64 (siteAt index).offset)
    (inc : pc + 4#64 = next) (ptr : s.regs.get? .x11 = some addr)
    (inside : (input initial).Contains addr) :
    RegisterRun layout base s [event base index addr]
      (advance s next .x5 ((virtualMemory layout initial addr).zeroExtend 64)) := by
  let before := put s .nextPC next
  have keepNext := update_keeps s .nextPC next rfl
  have env := ctx.keep keepNext rfl
  let value := (virtualMemory layout initial addr).zeroExtend 64
  obtain ⟨status, mode, atStatus, mp, translation⟩ := entry.platform.dataProfile before env.kept env.machine
  have user := (env.kept.protectedRegisters .cur_privilege rfl).trans entry.platform.user
  have loan := entry.platform.readRAM before env.kept env.machine addr inside
  have fresh := entry.platform.addressUnmasked before env.kept env.machine addr inside
  have know : before.regs.get? .x11 = some addr :=
    (read_put_other _ _ _ _ (by decide)).trans ptr
  have execute := run_load_byte mode know fresh atStatus mp user translation loan.ordinary
  have scalar : (siteAt index).scalar = .LOAD (0, .Regidx 11, .Regidx 5, true, 1) := by
    rcases indices with rfl | rfl <;> rfl
  have width : (siteAt index).encoding.width = 4 := by rcases indices with rfl | rfl <;> rfl
  have exec : (executeScalar (siteAt index).scalar).run before =
      .ok (.Retire_Success ()) (put before .x5 value) := by
    rw [scalar]
    change (execute_LOAD 0 (.Regidx 11) (.Regidx 5) true 1).run before = _
    have head : (codeView layout before).byteAt addr = virtualMemory layout initial addr :=
      env.inputStable addr inside
    rwa [head] at execute
  have nextPC : (put before .x5 value).regs.get? .nextPC = some next :=
    (read_put_other _ _ _ _ (by decide)).trans (read_put _ _ _)
  have inc' : pc + BitVec.ofNat 64 (siteAt index).encoding.width = next := by rw [width]; exact inc
  have step := retire_site (site_member index) pc next atPC (inc' ▸ exec) nextPC
  refine record entry ctx index (sitePC ▸ atPC) ?_ step (advance_frame _ _ _ _ rfl) ?_ (retains_advance _ _ _ _)
  · have p : source s = addr := by unfold source; rw [ptr]; rfl
    unfold event
    rw [← sitePC, p]
    rcases indices with rfl | rfl <;> rfl
  · rcases indices with rfl | rfl <;> rfl

private theorem taken_load {layout : Placement} {initial s : Machine} {base : Address}
    (entry : Entry layout initial base) (ctx : Context layout base initial s)
    (index : Fin 36) (indices : index = 5 ∨ index = 30)
    (pc next addr : Address) (atPC : s.regs.get? .PC = some pc)
    (sitePC : pc = base + BitVec.ofNat 64 (siteAt index).offset)
    (inc : pc + 4#64 = next) (ptr : s.regs.get? .x10 = some addr)
    (bit : BitVec 8) (haveByte : s.regs.get? .x5 = some (bit.zeroExtend 64))
    (inside : (output layout initial).Contains addr) :
    RegisterRun layout base s [event base index addr bit] (storePost layout s next addr bit) := by
  let before := put s .nextPC next
  have ctxBefore := ctx.keep (update_keeps s .nextPC next rfl) rfl
  have grant := entry.platform.storeRAM before ctxBefore.kept ctxBefore.machine addr inside
  have execute := run_store_byte grant ((read_put_other _ _ _ _ (by decide)).trans ptr)
    ((read_put_other _ _ _ _ (by decide)).trans haveByte)
  have p : pointer s = addr := by unfold pointer; rw [ptr]; rfl
  have value : (bit.zeroExtend 64).truncate 8 = bit := by
    simp [BitVec.truncate_eq_setWidth, BitVec.zeroExtend, BitVec.setWidth_setWidth_of_le]
  have width : (siteAt index).encoding.width = 4 := by rcases indices with rfl | rfl <;> rfl
  have scalar : (siteAt index).scalar = .STORE (0, .Regidx 5, .Regidx 10, 1) := by
    rcases indices with rfl | rfl <;> rfl
  have observed : storeValue s (siteAt index) = bit := by
    unfold storeValue
    rw [scalar]
    simp [haveByte, value]
  refine store_step entry ctx index pc next addr bit atPC sitePC (by rw [width]; exact inc) p observed ?_ ?_ ?_
  · rcases indices with rfl | rfl <;> rfl
  · rcases indices with rfl | rfl <;> rfl
  · rw [scalar]
    exact value ▸ execute

private theorem uniform_load_step {layout : Placement} {initial s : Machine} {base : Address}
    (entry : Entry layout initial base) (ctx : Context layout base initial s)
    (index : Fin 36) (indices : index = 2 ∨ index = 29)
    (pc next addr : Address) (atPC : s.regs.get? .PC = some pc)
    (sitePC : pc = base + BitVec.ofNat 64 (siteAt index).offset)
    (inc : pc + 4#64 = next) (ptr : s.regs.get? .x11 = some addr)
    (inside : (input initial).Contains addr) :
    Spine layout base initial s [event base index addr]
      (advance s next .x5 ((virtualMemory layout initial addr).zeroExtend 64)) := by
  apply Spine.one
  intro d
  exact load_step entry (d.stable _ ctx) index indices pc next addr atPC sitePC inc ptr inside

private theorem uniform_taken_load {layout : Placement} {initial s : Machine} {base : Address}
    (entry : Entry layout initial base) (ctx : Context layout base initial s)
    (index : Fin 36) (indices : index = 5 ∨ index = 30)
    (pc next addr : Address) (atPC : s.regs.get? .PC = some pc)
    (sitePC : pc = base + BitVec.ofNat 64 (siteAt index).offset)
    (inc : pc + 4#64 = next) (ptr : s.regs.get? .x10 = some addr)
    (bit : BitVec 8) (haveByte : s.regs.get? .x5 = some (bit.zeroExtend 64))
    (inside : (output layout initial).Contains addr) :
    Spine layout base initial s [event base index addr bit] (storePost layout s next addr bit) := by
  apply Spine.one
  intro d
  have eq : d.atState (storePost layout s next addr bit) =
      storePost layout (d.atState s) next addr bit := by
    unfold Edit.atState storePost put patchRAM
    simp only [d.commute _ _ _ inside]
  rw [eq]
  exact taken_load entry (d.stable _ ctx) index indices pc next addr atPC sitePC inc ptr bit haveByte inside

private theorem copy_round {layout : Placement} {initial s : Machine} {base : Address} (i headCount n : Nat)
    (entry : Entry layout initial base) (ctx : Context layout base initial s)
    (pc : s.regs.get? .PC = some (base + 90#64))
    (count : s.regs.get? .x12 = some (BitVec.ofNat 64 (n + 1))) (fit : n + 1 < 2^64)
    (src : s.regs.get? .x11 = some (source initial + BitVec.ofNat 64 i))
    (dst : s.regs.get? .x10 = some (pointer initial + BitVec.ofNat 64 (headCount + i)))
    (sourceValid : i < (input initial).size) (destValid : headCount + i < (output layout initial).size) :
    ∃ t, Spine layout base initial s
      [event base 28, event base 29 (source initial + BitVec.ofNat 64 i),
        event base 30 (pointer initial + BitVec.ofNat 64 (headCount + i))
          (virtualMemory layout initial (source initial + BitVec.ofNat 64 i)),
        event base 31, event base 32, event base 33, event base 34] t ∧
      Context layout base initial t ∧ t.regs.get? .PC = some (base + 90#64) ∧
      t.regs.get? .x11 = some (source initial + BitVec.ofNat 64 (i + 1)) ∧
      t.regs.get? .x10 = some (pointer initial + BitVec.ofNat 64 (headCount + (i + 1))) ∧
      t.regs.get? .x12 = some (BitVec.ofNat 64 n) := by
  let p := pointer initial + BitVec.ofNat 64 (headCount + i)
  let q := source initial + BitVec.ofNat 64 i
  let b := virtualMemory layout initial q
  let nBits := BitVec.ofNat 64 (n + 1)
  have nz : nBits ≠ 0#64 := by
    intro h
    have nat := congrArg BitVec.toNat h
    change (n + 1) % 2^64 = 0 at nat
    rw [Nat.mod_eq_of_lt fit] at nat
    omega
  have inSource : (input initial).Contains q := in_region entry.inputExtent i sourceValid
  have inDest : (output layout initial).Contains p := in_region entry.outputExtent (headCount + i) destValid
  let s1 := branched s (base + 92#64) (base + 108#64) false
  have ctx1 := branch_context ctx (base + 92#64) (base + 108#64) false
  have r1 : Spine layout base initial s [event base 28] s1 := by
    let before := put s .nextPC (base + 92#64)
    have env := ctx.kept.trans (update_keeps s .nextPC (base + 92#64) rfl)
    have here : before.regs.get? .PC = some (base + 90#64) :=
      (read_put_other _ _ _ _ (by decide)).trans pc
    have bits : before.regs.get? .x12 = some nBits :=
      (read_put_other _ _ _ _ (by decide)).trans count
    have even : Sail.BitVec.access (base + 90#64 + 18#64) 0 = 0#1 := by
      rw [add_offset base 90 18]
      exact insn_target entry 108 (by decide) (by decide)
    apply uniform_branch_step entry ctx 28 (base + 90#64) (base + 92#64) (base + 108#64) false
      pc rfl (add_offset base 90 2) rfl rfl
    intro d
    have eq := run_branch (d.atState before) (base + 90#64) nBits here bits even (entry.platform.profile (d.atState before) ⟨env.protectedRegisters,env.tags,env.effects,env.counter,env.choice⟩).1
    simpa [nz] using eq
  have q1 : s1.regs.get? .x11 = some q := (branch_other _ _ _ _ _ (by decide) (by decide)).trans src
  let s2 := advance s1 (base + 96#64) .x5 (b.zeroExtend 64)
  have ctx2 := advance_context ctx1 (base + 96#64) .x5 (b.zeroExtend 64) rfl
  have r2 : Spine layout base initial s1 [event base 29 q] s2 :=
    uniform_load_step entry ctx1 29 (.inr rfl) _ _ q (branch_pc _ _ _ _) rfl (add_offset base 92 4) q1 inSource
  have p2 : s2.regs.get? .x10 = some p :=
    (advance_other _ _ _ _ _ (by decide) (by decide) (by decide)).trans
      ((branch_other _ _ _ _ _ (by decide) (by decide)).trans dst)
  let s3 := storePost layout s2 (base + 100#64) p b
  have ctx3 := store_context entry ctx2 (base + 100#64) p b inDest
  have r3 : Spine layout base initial s2 [event base 30 p b] s3 :=
    uniform_taken_load entry ctx2 30 (.inr rfl) _ _ p (advance_pc _ _ _ _) rfl (add_offset base 96 4) p2 b
      (advance_written _ _ _ _ (by decide)) inDest
  let s4 := advance s3 (base + 102#64) .x10 (p + 1#64)
  have ctx4 := advance_context ctx3 (base + 102#64) .x10 (p + 1#64) rfl
  have r4 : Spine layout base initial s3 [event base 31] s4 := by
    apply uniform_linear entry ctx3 31 (base + 100#64) (base + 102#64) .x10 (p+1#64) rfl (by decide)
      (store_pc _ _ _ _ _) rfl (add_offset base 100 2) rfl rfl
    intro d
    exact increment_pointer _ _ ((read_put_other _ _ _ _ (by decide)).trans
      ((storeOther _ _ _ _ _ _ (by decide) (by decide)).trans p2))
  let s5 := advance s4 (base + 104#64) .x11 (q + 1#64)
  have ctx5 := advance_context ctx4 (base + 104#64) .x11 (q + 1#64) rfl
  have r5 : Spine layout base initial s4 [event base 32] s5 := by
    apply uniform_linear entry ctx4 32 (base + 102#64) (base + 104#64) .x11 (q+1#64) rfl (by decide)
      (advance_pc _ _ _ _) rfl (add_offset base 102 2) rfl rfl
    intro d
    exact advance_source _ _ ((read_put_other _ _ _ _ (by decide)).trans
      ((advance_other _ _ _ _ _ (by decide) (by decide) (by decide)).trans
        ((storeOther _ _ _ _ _ _ (by decide) (by decide)).trans
          ((advance_other _ _ _ _ _ (by decide) (by decide) (by decide)).trans q1))))
  let s6 := advance s5 (base + 106#64) .x12 (BitVec.ofNat 64 n)
  have ctx6 := advance_context ctx5 (base + 106#64) .x12 (BitVec.ofNat 64 n) rfl
  have r6 : Spine layout base initial s5 [event base 33] s6 := by
    apply uniform_linear entry ctx5 33 (base + 104#64) (base + 106#64) .x12 (BitVec.ofNat 64 n) rfl (by decide)
      (advance_pc _ _ _ _) rfl (add_offset base 104 2) rfl rfl
    intro d
    have d : nBits - 1#64 = BitVec.ofNat 64 n := by
      change BitVec.ofNat 64 (n + 1) - BitVec.ofNat 64 1 = _
      rw [BitVec.ofNat_add]
      exact BitVec.add_sub_cancel _ _
    rw [← d]
    exact decrement _ _ ((read_put_other _ _ _ _ (by decide)).trans
      ((advance_other _ _ _ _ _ (by decide) (by decide) (by decide)).trans
        ((advance_other _ _ _ _ _ (by decide) (by decide) (by decide)).trans
          ((storeOther _ _ _ _ _ _ (by decide) (by decide)).trans
            ((advance_other _ _ _ _ _ (by decide) (by decide) (by decide)).trans
              ((branch_other _ _ _ _ _ (by decide) (by decide)).trans count))))))
  let t := branched s6 (base + 108#64) (base + 90#64) true
  have r7 : Spine layout base initial s6 [event base 34] t := by
    let before := put s6 .nextPC (base + 108#64)
    have env := ctx6.kept.trans (update_keeps s6 .nextPC (base + 108#64) rfl)
    have aligned : Sail.BitVec.access (base + 106#64 - 16#64) 0 = 0#1 := by
      rw [BitVec.sub_eq_add_neg, BitVec.add_assoc]
      exact insn_target entry 90 (by decide) (by decide)
    apply uniform_branch_step entry ctx6 34 (base + 106#64) (base + 108#64) (base + 90#64) true
      (advance_pc _ _ _ _) rfl (add_offset base 106 2) rfl rfl
    intro d
    have jump := run_jump_back_16 (d.atState before) (base + 106#64) (base + 108#64)
      ((read_put_other _ _ _ _ (by decide)).trans (advance_pc _ _ _ _))
      (read_put _ _ _) aligned (entry.platform.profile (d.atState before) ⟨env.protectedRegisters,env.tags,env.effects,env.counter,env.choice⟩).1
    simpa only [BitVec.sub_eq_add_neg, BitVec.add_assoc] using jump
  refine ⟨t, r1.trans (r2.trans (r3.trans (r4.trans (r5.trans (r6.trans r7))))),
    branch_context ctx6 _ _ _, branch_pc _ _ _ _, ?_, ?_, ?_⟩
  · rw [← add_offset (source initial) i 1]
    exact (branch_other _ _ _ _ _ (by decide) (by decide)).trans
      ((advance_other _ _ _ _ _ (by decide) (by decide) (by decide)).trans
        (advance_written _ _ _ _ (by decide)))
  · rw [show headCount + (i + 1) = headCount + i + 1 by omega, ← add_offset (pointer initial) (headCount + i) 1]
    exact (branch_other _ _ _ _ _ (by decide) (by decide)).trans
      ((advance_other _ _ _ _ _ (by decide) (by decide) (by decide)).trans
        ((advance_other _ _ _ _ _ (by decide) (by decide) (by decide)).trans
          (advance_written _ _ _ _ (by decide))))
  · exact (branch_other _ _ _ _ _ (by decide) (by decide)).trans (advance_written _ _ _ _ (by decide))

private theorem copy_loop {layout : Placement} {initial s : Machine} {base : Address} (headCount i n : Nat)
    (entry : Entry layout initial base) (ctx : Context layout base initial s)
    (sourceFit : i + n ≤ (input initial).size) (destFit : headCount + i + n ≤ (output layout initial).size)
    (pc : s.regs.get? .PC = some (base + 90#64))
    (count : s.regs.get? .x12 = some (BitVec.ofNat 64 n)) (fit : n < 2^64)
    (src : s.regs.get? .x11 = some (source initial + BitVec.ofNat 64 i))
    (dst : s.regs.get? .x10 = some (pointer initial + BitVec.ofNat 64 (headCount + i))) :
    ∃ t, Spine layout base initial s
      (copyTrace base (pointer initial + BitVec.ofNat 64 (headCount + i)) (source initial + BitVec.ofNat 64 i)
        (readBytes layout initial (source initial + BitVec.ofNat 64 i) n)) t ∧
      t.regs.get? .PC = some (link initial) ∧
      t.regs.get? .x10 = some (pointer initial + BitVec.ofNat 64 (headCount + i + n)) := by
  induction n generalizing s i with
  | zero =>
    let u := branched s (base + 92#64) (base + 108#64) true
    have next := branch_context ctx (base + 92#64) (base + 108#64) true
    have step : Spine layout base initial s [event base 28] u := by
      let before := put s .nextPC (base + 92#64)
      have env := ctx.kept.trans (update_keeps s .nextPC (base + 92#64) rfl)
      have here : before.regs.get? .PC = some (base + 90#64) :=
        (read_put_other _ _ _ _ (by decide)).trans pc
      have bits : before.regs.get? .x12 = some 0#64 :=
        (read_put_other _ _ _ _ (by decide)).trans count
      have even : Sail.BitVec.access (base + 90#64 + 18#64) 0 = 0#1 := by
        rw [add_offset base 90 18]
        exact insn_target entry 108 (by decide) (by decide)

      apply uniform_branch_step entry ctx 28 (base + 90#64) (base + 92#64) (base + 108#64) true
        pc rfl (add_offset base 90 2) rfl rfl
      intro d
      have eq := run_branch (d.atState before) (base + 90#64) 0#64 here bits even (entry.platform.profile (d.atState before) ⟨env.protectedRegisters,env.tags,env.effects,env.counter,env.choice⟩).1
      simpa only [add_offset base 90 18] using eq
    obtain ⟨t, finish, ret, out⟩ := return_at entry next 35 (.inr rfl) (branch_pc _ _ _ _)
    exact ⟨t, step.trans finish, ret, out.trans ((branch_other _ _ _ _ _ (by decide) (by decide)).trans dst)⟩
  | succ n ih =>
    obtain ⟨u, first, context, ipc, nextSrc, nextDst, nextCount⟩ :=
      copy_round i headCount n entry ctx pc count fit src dst (by omega) (by omega)
    obtain ⟨t, tail, ret, ptr⟩ := ih (i + 1) context (by omega) (by omega) ipc nextCount (by omega) nextSrc nextDst
    rw [show headCount + (i + 1) = headCount + i + 1 by omega, ← add_offset (pointer initial) (headCount + i) 1,
      ← add_offset (source initial) i 1] at tail
    refine ⟨t, first.trans tail, ret, ?_⟩
    simpa [Nat.add_assoc, Nat.add_comm 1 n] using ptr

theorem data_length (layout : Placement) (s : Machine) :
    (dataBytes layout s).length = (inputValue s).toNat := by
  have count (p : Address) (n : Nat) : (readBytes layout s p n).length = n := by
    induction n generalizing p with
    | zero => rfl
    | succ n ih => simp [readBytes,ih]
  exact count _ _

theorem data_one {layout : Placement} {s : Machine} (one : inputValue s = 1#64) :
    dataBytes layout s = [virtualMemory layout s (source s)] := by
  unfold dataBytes
  rw [one]
  rfl

theorem literal_result {layout : Placement} {s : Machine} (h : literal layout s) :
    result layout s = [virtualMemory layout s (source s)] := by
  exact by simp [result, data_one h.1, reference, show (virtualMemory layout s (source s)).toNat < 128 from h.2]

theorem general_result {layout : Placement} {s : Machine} (h : ¬literal layout s) :
    result layout s = header (inputValue s) ++ dataBytes layout s := by
  by_cases one : inputValue s = 1#64
  · have n : ¬(virtualMemory layout s (source s)).toNat < 128 := fun lt => h ⟨one, lt⟩
    simp [result, data_one one, reference, n, one]
  · have len : BitVec.ofNat 64 (dataBytes layout s).length = inputValue s := by rw [data_length]; simp [BitVec.ofNat_toNat]
    have notOne : (dataBytes layout s).length ≠ 1 := by
      rw [data_length]
      intro e
      apply one
      exact BitVec.eq_of_toNat_eq e
    unfold result
    rw [← len]
    generalize dataBytes layout s = bytes at notOne ⊢
    cases bytes with
    | nil => rfl
    | cons b rest =>
      cases rest with
      | nil => exact False.elim (notOne rfl)
      | cons b rest => rfl

private theorem output_first {layout : Placement} {initial : Machine} {base : Address}
    (entry : Entry layout initial base) :
    (output layout initial).Contains (pointer initial) := by
  have positive : 0 < (output layout initial).size := by
    change 0 < (result layout initial).length
    by_cases h : literal layout initial
    · rw [literal_result h]; exact Nat.zero_lt_succ _
    · rw [general_result h, List.length_append, header_length]
      split <;> omega
  simpa [output] using in_region entry.outputExtent 0 positive

private theorem long_finish {layout : Placement} {initial s : Machine} {base : Address}
    (entry : Entry layout initial base) (ctx : Context layout base initial s)
    (pc : s.regs.get? .PC = some (base + 60#64))
    (count : s.regs.get? .x6 = some (BitVec.ofNat 64 (lengthBytes (inputValue initial))))
    (ptr : s.regs.get? .x10 = some (pointer initial))
    (atLen : s.regs.get? .x12 = some (inputValue initial))
    (large : ¬ (inputValue initial).toNat ≤ 55) :
    ∃ t, Spine layout base initial s
      ([event base 19, event base 20 (pointer initial) (Discv5.RLPHeader.prefixByte (inputValue initial) 0x80#64),
        event base 21, event base 22] ++
        writeTrace base (inputValue initial) (lengthBytes (inputValue initial)) (pointer initial + 1#64)) t ∧
      Context layout base initial t ∧ t.regs.get? .PC = some (base + 90#64) ∧
      t.regs.get? .x10 = some (pointer initial + BitVec.ofNat 64 (header (inputValue initial)).length) ∧
      t.regs.get? .x12 = some (inputValue initial) ∧ t.regs.get? .x11 = s.regs.get? .x11 := by
  let addr := pointer initial
  let n := lengthBytes (inputValue initial)
  let outTag := BitVec.ofNat 64 n + 183#64
  let byte := Discv5.RLPHeader.prefixByte (inputValue initial) 0x80#64
  let s2 := advance s (base + 64#64) .x28 outTag
  have ctx2 := advance_context ctx (base + 64#64) .x28 outTag rfl
  have e2 : Spine layout base initial s [event base 19] s2 := by
    apply uniform_linear entry ctx 19 (base + 60#64) (base + 64#64) .x28 outTag rfl (by decide)
      pc rfl (add_offset base 60 4) rfl rfl
    intro d
    exact add_tag_offset _ _ ((read_put_other _ _ _ _ (by decide)).trans count)
  let s3 := storePost layout s2 (base + 68#64) addr byte
  have inside := output_first entry
  have ctx3 := store_context entry ctx2 (base + 68#64) addr byte inside
  have ptr2 : s2.regs.get? .x10 = some addr :=
    (advance_other _ _ _ _ _ (by decide) (by decide) (by decide)).trans
      ptr
  have byteRelation : outTag.truncate 8 = byte := by
    rw [show byte = BitVec.ofNat 8 (183+n) from if_neg large]
    change (BitVec.ofNat 64 n + BitVec.ofNat 64 183).setWidth 8 = _
    rw [← BitVec.ofNat_add, BitVec.setWidth_ofNat_of_le (by decide), Nat.add_comm]
  have e3 : Spine layout base initial s2 [event base 20 addr byte] s3 := by
    let u := put s2 .nextPC (base + 68#64)
    have now := ctx2.keep (update_keeps s2 .nextPC (base + 68#64) rfl) rfl
    have x28 : u.regs.get? .x28 = some outTag :=
      (read_put_other _ _ _ _ (by decide)).trans (advance_written _ _ _ _ (by decide))
    have ptrEq : pointer s2 = addr := by change (s2.regs.get? .x10).getD 0 = _; rw [ptr2]; rfl
    have byteEq : storeValue s2 (siteAt 20) = byte := by
      change ((s2.regs.get? .x28).getD 0).truncate 8 = _
      rw [advance_written _ _ _ _ (by decide)]
      exact byteRelation
    apply uniform_store_step entry ctx2 20 (base + 64#64) (base + 68#64) addr byte
      (advance_pc _ _ _ _) rfl (add_offset base 64 4) ptrEq byteEq rfl rfl inside
    intro d
    have same := d.stable u now
    have grant := entry.platform.storeRAM (d.atState u) same.kept same.machine addr inside
    rw [← byteRelation]
    exact store_length_byte grant ((read_put_other _ _ _ _ (by decide)).trans ptr2) x28
  let s4 := advance s3 (base + 70#64) .x10 (addr + 1#64)
  have ctx4 := advance_context ctx3 (base + 70#64) .x10 (addr + 1#64) rfl
  have e4 : Spine layout base initial s3 [event base 21] s4 := by
    apply uniform_linear entry ctx3 21 (base + 68#64) (base + 70#64) .x10 (addr + 1#64) rfl (by decide)
      (store_pc _ _ _ _ _) rfl (add_offset base 68 2) rfl rfl
    intro d
    exact increment_pointer _ _ ((read_put_other _ _ _ _ (by decide)).trans
      ((storeOther _ _ _ _ _ _ (by decide) (by decide)).trans ptr2))
  let s5 := advance s4 (base + 74#64) .x7 (bitCount n)
  have ctx5 := advance_context ctx4 (base + 74#64) .x7 (bitCount n) rfl
  have e5 : Spine layout base initial s4 [event base 22] s5 := by
    let u := put s4 .nextPC (base + 74#64)
    have x6 : u.regs.get? .x6 = some (BitVec.ofNat 64 n) :=
      (read_put_other _ _ _ _ (by decide)).trans
        ((advance_other _ _ _ _ _ (by decide) (by decide) (by decide)).trans
          ((storeOther _ _ _ _ _ _ (by decide) (by decide)).trans
            ((advance_other _ _ _ _ _ (by decide) (by decide) (by decide)).trans
              count)))
    have scale : BitVec.ofNat 64 n <<< 3 = bitCount n := by
      rw [Discv5.StoreBE.initial_count]
      have small : n < 2^64 := by have lim : n ≤ 8 := Discv5.RLPHeader.lengthBytes_bound (inputValue initial); omega
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt small]
    apply uniform_linear entry ctx4 22 (base + 70#64) (base + 74#64) .x7 (bitCount n) rfl (by decide)
      (advance_pc _ _ _ _) rfl (add_offset base 70 4) rfl rfl
    intro d
    rw [← scale]
    exact scale_shift (d.atState u) _ x6
  have nonzero : n ≠ 0 := by
    have pos : 0 < n := Discv5.RLPHeader.lengthBytes_positive _ (Nat.lt_of_not_ge large)
    omega
  have startPC : s5.regs.get? .PC = some (if n = 0 then base + 90#64 else base + 74#64) := by
    rw [if_neg nonzero]
    exact advance_pc _ _ _ _
  have startPtr : s5.regs.get? .x10 = some (addr + 1#64) :=
    (advance_other _ _ _ _ _ (by decide) (by decide) (by decide)).trans
      (advance_written _ _ _ _ (by decide))
  have same (r : Register) (h : r = .x11 ∨ r = .x12) : s5.regs.get? r = s.regs.get? r := by
    rcases h with rfl | rfl <;>
      exact (advance_other _ _ _ _ _ (by decide) (by decide) (by decide)).trans
        ((advance_other _ _ _ _ _ (by decide) (by decide) (by decide)).trans
          ((storeOther _ _ _ _ _ _ (by decide) (by decide)).trans
            (advance_other _ _ _ _ _ (by decide) (by decide) (by decide))))
  have fit : 1 + n ≤ (output layout initial).size := by
    rw [show (output layout initial).size = (header (inputValue initial)).length +
      (dataBytes layout initial).length by
        change (result layout initial).length = _
        rw [general_result (fun h => by have eq := h.1; rw [eq] at large; exact large (by decide)),
          List.length_append], header_length, if_neg large]
    omega
  obtain ⟨t, tail, frame, ret, len, src, value⟩ := write_loop entry ctx5 1 n
    (show n ≤ 8 from Discv5.RLPHeader.lengthBytes_bound _) fit startPC
    ((same .x12 (.inr rfl)).trans atLen) (advance_written _ _ _ _ (by decide)) startPtr
  refine ⟨t, e2.trans (e3.trans (e4.trans (e5.trans tail))), frame, ret, ?_, len,
    src.trans (same .x11 (.inl rfl))⟩
  rw [header_length, if_neg large]
  simpa [Nat.add_comm 1 n] using value

private theorem short_header {layout : Placement} {initial s : Machine} {base : Address}
    (entry : Entry layout initial base) (ctx : Context layout base initial s)
    (pc : s.regs.get? .PC = some (base + 34#64))
    (atLen : s.regs.get? .x12 = some (inputValue initial))
    (ptr : s.regs.get? .x10 = some (pointer initial))
    (small : (inputValue initial).toNat ≤ 55) :
    ∃ t, Spine layout base initial s (headerTrace base (pointer initial) (inputValue initial)) t ∧
      Context layout base initial t ∧ t.regs.get? .PC = some (base + 90#64) ∧
      t.regs.get? .x10 = some (pointer initial + BitVec.ofNat 64 (header (inputValue initial)).length) ∧
      t.regs.get? .x12 = some (inputValue initial) ∧ t.regs.get? .x11 = s.regs.get? .x11 := by
  let p := pointer initial
  let v := inputValue initial
  let tag := v + 128#64
  let mark := Discv5.RLPHeader.prefixByte v 0x80#64
  have byte : tag.truncate 8 = mark := by
    rw [show mark = BitVec.ofNat 8 (128 + v.toNat) from if_pos small,
      BitVec.truncate_eq_setWidth, BitVec.setWidth_add _ _ (by decide), BitVec.ofNat_add, BitVec.add_comm]
    rfl
  let s1 := advance s (base + 38#64) .x6 tag
  have ctx1 := advance_context ctx (base + 38#64) .x6 tag rfl
  have a : Spine layout base initial s [event base 10] s1 := by
    apply uniform_linear entry ctx 10 (base + 34#64) (base + 38#64) .x6 tag rfl (by decide) pc rfl
      (add_offset base 34 4) rfl rfl
    intro d
    exact short_tag _ _ ((read_put_other _ _ _ _ (by decide)).trans atLen)
  have p1 : s1.regs.get? .x10 = some p :=
    (advance_other _ _ _ _ _ (by decide) (by decide) (by decide)).trans ptr
  let s2 := storePost layout s1 (base + 42#64) p mark
  have inside := output_first entry
  have ctx2 := store_context entry ctx1 (base + 42#64) p mark inside
  have b : Spine layout base initial s1 [event base 11 p mark] s2 := by
    let before := put s1 .nextPC (base + 42#64)
    have now := ctx1.keep (update_keeps s1 .nextPC (base + 42#64) rfl) rfl

    have pEq : pointer s1 = p := by unfold pointer; rw [p1]; rfl
    have value : storeValue s1 (siteAt 11) = mark := by
      change ((s1.regs.get? .x6).getD 0).truncate 8 = _
      rw [advance_written _ _ _ _ (by decide)]
      exact byte
    apply uniform_store_step entry ctx1 11 (base + 38#64) (base + 42#64) p mark
      (advance_pc _ _ _ _) rfl (add_offset base 38 4) pEq value rfl rfl inside
    intro d
    have same := d.stable before now
    have grant := entry.platform.storeRAM (d.atState before) same.kept same.machine p inside
    rw [← byte]
    exact store_short_byte grant ((read_put_other _ _ _ _ (by decide)).trans p1)
      ((read_put_other _ _ _ _ (by decide)).trans (advance_written _ _ _ _ (by decide)))
  let s3 := advance s2 (base + 44#64) .x10 (p+1#64)
  have ctx3 := advance_context ctx2 (base + 44#64) .x10 (p+1#64) rfl
  have c : Spine layout base initial s2 [event base 12] s3 := by
    apply uniform_linear entry ctx2 12 (base + 42#64) (base + 44#64) .x10 (p+1#64) rfl (by decide)
      (store_pc _ _ _ _ _) rfl (add_offset base 42 2) rfl rfl
    intro d
    exact increment_pointer _ _ ((read_put_other _ _ _ _ (by decide)).trans
      ((storeOther _ _ _ _ _ _ (by decide) (by decide)).trans p1))
  let t := branched s3 (base + 46#64) (base + 90#64) true
  have d : Spine layout base initial s3 [event base 13] t := by
    let before := put s3 .nextPC (base + 46#64)
    have env := ctx3.kept.trans (update_keeps s3 .nextPC (base + 46#64) rfl)
    have atPC := (read_put_other s3 .nextPC .PC (base + 46#64) (by decide)).trans (advance_pc _ _ _ _)
    have even : Sail.BitVec.access (base + 44#64 + 46#64) 0 = 0#1 := by
      rw [add_offset base 44 46]
      exact insn_target entry 90 (by decide) (by decide)
    apply uniform_branch_step entry ctx3 13 (base + 44#64) (base + 46#64) (base + 90#64) true
      (advance_pc _ _ _ _) rfl (add_offset base 44 2) rfl rfl
    intro d
    have jump := jump_forward (d.atState before) (base + 44#64) (base + 46#64) atPC
      (read_put _ _ _) even (entry.platform.profile (d.atState before) ⟨env.protectedRegisters,env.tags,env.effects,env.counter,env.choice⟩).1
    rwa [add_offset base 44 46] at jump
  have same (r : Register) (h : r = .x11 ∨ r = .x12) : t.regs.get? r = s.regs.get? r := by
    rcases h with rfl | rfl <;>
      exact (branch_other _ _ _ _ _ (by decide) (by decide)).trans
        ((advance_other _ _ _ _ _ (by decide) (by decide) (by decide)).trans
          ((storeOther _ _ _ _ _ _ (by decide) (by decide)).trans
            (advance_other _ _ _ _ _ (by decide) (by decide) (by decide))))
  refine ⟨t, by simpa [headerTrace, small, v, p, mark] using a.trans (b.trans (c.trans d)),
    branch_context ctx3 _ _ _, branch_pc _ _ _ _, ?_, (same .x12 (.inr rfl)).trans atLen, same .x11 (.inl rfl)⟩
  rw [header_length, if_pos small]
  exact (branch_other _ _ _ _ _ (by decide) (by decide)).trans (advance_written _ _ _ _ (by decide))

private structure Args (initial s : Machine) : Prop where
  dest : s.regs.get? .x10 = some (pointer initial)
  src : s.regs.get? .x11 = some (source initial)
  len : s.regs.get? .x12 = some (inputValue initial)

private theorem Args.update {initial s : Machine} (args : Args initial s) (next : Address)
    (r : Register) (v : RegisterType r) (d : .x10 ≠ r) (q : .x11 ≠ r) (n : .x12 ≠ r) :
    Args initial (advance s next r v) :=
  ⟨(advance_other _ _ _ _ _ (by decide) (by decide) d).trans args.dest,
    (advance_other _ _ _ _ _ (by decide) (by decide) q).trans args.src,
    (advance_other _ _ _ _ _ (by decide) (by decide) n).trans args.len⟩

private theorem Args.branch {initial s : Machine} (args : Args initial s) (fall target : Address) (take : Bool) :
    Args initial (branched s fall target take) :=
  ⟨(branch_other _ _ _ _ _ (by decide) (by decide)).trans args.dest,
    (branch_other _ _ _ _ _ (by decide) (by decide)).trans args.src,
    (branch_other _ _ _ _ _ (by decide) (by decide)).trans args.len⟩

private theorem input_branch {layout : Placement} {s : Machine} {base : Address} (entry : Entry layout s base) :
    ∃ t, Spine layout base s s [event base 0, event base 1] t ∧ Context layout base s t ∧ Args s t ∧
      t.regs.get? .PC = some (if inputValue s = 1#64 then base + 6#64 else base + 26#64) := by
  let u := advance s (base + 2#64) .x5 1#64
  have ctx := Context.refl entry
  have orig : Args s s := ⟨entry.pointerValue,entry.sourceValue,entry.lengthValue⟩
  have env := advance_context ctx (base + 2#64) .x5 1#64 rfl
  have args := orig.update (base + 2#64) .x5 1#64 (by decide) (by decide) (by decide)
  have r0 : Spine layout base s s [event base 0] u := by
    apply uniform_linear entry ctx 0 base (base + 2#64) .x5 1#64 rfl (by decide) entry.pc
      (BitVec.add_zero _).symm rfl rfl rfl
    intro d
    exact one _
  let take := decide (inputValue s ≠ 1#64)
  let t := branched u (base + 6#64) (base + 26#64) take
  have r1 : Spine layout base s u [event base 1] t := by
    let before := put u .nextPC (base + 6#64)
    have frame := env.kept.trans (update_keeps u .nextPC (base + 6#64) rfl)
    have atPC := (read_put_other u .nextPC .PC (base + 6#64) (by decide)).trans (advance_pc _ _ _ _)
    have count := (read_put_other u .nextPC .x12 (base + 6#64) (by decide)).trans args.len
    have reg := (read_put_other u .nextPC .x5 (base + 6#64) (by decide)).trans (advance_written _ _ _ _ (by decide))
    have aligned : Sail.BitVec.access (base + 2#64 + 24#64) 0 = 0#1 := by
      rw [add_offset base 2 24]
      exact insn_target entry 26 (by decide) (by decide)
    apply uniform_branch_step entry env 1 (base + 2#64) (base + 6#64) (base + 26#64) take
      (advance_pc _ _ _ _) rfl (add_offset base 2 4) rfl rfl
    intro d
    have b := compare_one (d.atState before) (base + 2#64) (inputValue s) atPC count reg aligned
      (entry.platform.profile (d.atState before) ⟨frame.protectedRegisters,frame.tags,frame.effects,frame.counter,frame.choice⟩).1
    rw [add_offset base 2 24] at b
    by_cases h : inputValue s = 1#64 <;> simpa [take,h] using b
  refine ⟨t, r0.trans r1, branch_context env _ _ _, args.branch _ _ _, ?_⟩
  have pc := branch_pc u (base + 6#64) (base + 26#64) take
  by_cases one : inputValue s = 1#64 <;> simpa [take,t,one] using pc

private theorem literal_branch {layout : Placement} {initial s : Machine} {base : Address}
    (entry : Entry layout initial base) (ctx : Context layout base initial s) (args : Args initial s)
    (pc : s.regs.get? .PC = some (base + 6#64)) (one : inputValue initial = 1#64) :
    ∃ t, Spine layout base initial s [event base 2 (source initial), event base 3, event base 4] t ∧
      Context layout base initial t ∧ Args initial t ∧
      t.regs.get? .x5 = some ((virtualMemory layout initial (source initial)).zeroExtend 64) ∧
      t.regs.get? .PC = some (if (virtualMemory layout initial (source initial)).toNat < 128
        then base + 18#64 else base + 26#64) := by
  let q := source initial
  let byte := virtualMemory layout initial q
  let v := byte.zeroExtend 64
  have inside : (input initial).Contains q := by
    have positive : 0 < (input initial).size := by change 0 < (inputValue initial).toNat; rw [one]; decide
    simpa [input,q] using in_region entry.inputExtent 0 positive
  let u := advance s (base + 10#64) .x5 v
  have envU := advance_context ctx (base + 10#64) .x5 v rfl
  have argsU := args.update (base + 10#64) .x5 v (by decide) (by decide) (by decide)
  have r0 : Spine layout base initial s [event base 2 q] u :=
    uniform_load_step entry ctx 2 (.inl rfl) _ _ q pc rfl (add_offset base 6 4) args.src inside
  let w := advance u (base + 14#64) .x6 128#64
  have envW := advance_context envU (base + 14#64) .x6 128#64 rfl
  have argsW := argsU.update (base + 14#64) .x6 128#64 (by decide) (by decide) (by decide)
  have r1 : Spine layout base initial u [event base 3] w := by
    apply uniform_linear entry envU 3 (base + 10#64) (base + 14#64) .x6 128#64 rfl (by decide)
      (advance_pc _ _ _ _) rfl (add_offset base 10 4) rfl rfl
    intro d
    exact limit_byte _
  have byteW : w.regs.get? .x5 = some v :=
    (advance_other _ _ _ _ _ (by decide) (by decide) (by decide)).trans (advance_written _ _ _ _ (by decide))
  let take := decide (¬byte.toNat < 128)
  let t := branched w (base + 18#64) (base + 26#64) take
  have word : v.toNat = byte.toNat := by
    exact BitVec.toNat_setWidth_of_le (by decide : 8 ≤ 64)
  have r2 : Spine layout base initial w [event base 4] t := by
    let before := put w .nextPC (base + 18#64)
    have env := envW.kept.trans (update_keeps w .nextPC (base + 18#64) rfl)
    have atPC := (read_put_other w .nextPC .PC (base + 18#64) (by decide)).trans (advance_pc _ _ _ _)
    have val := (read_put_other w .nextPC .x5 (base + 18#64) (by decide)).trans byteW
    have max := (read_put_other w .nextPC .x6 (base + 18#64) (by decide)).trans (advance_written _ _ _ _ (by decide))
    have aligned : Sail.BitVec.access (base + 14#64 + 12#64) 0 = 0#1 := by
      rw [add_offset base 14 12]
      exact insn_target entry 26 (by decide) (by decide)
    apply uniform_branch_step entry envW 4 (base + 14#64) (base + 18#64) (base + 26#64) take
      (advance_pc _ _ _ _) rfl (add_offset base 14 4) rfl rfl
    intro d
    have b := compare_byte (d.atState before) (base + 14#64) v atPC val max aligned (entry.platform.profile (d.atState before) ⟨env.protectedRegisters,env.tags,env.effects,env.counter,env.choice⟩).1
    rw [add_offset base 14 12, word] at b
    by_cases h : byte.toNat < 128 <;> simpa [take,h] using b
  refine ⟨t, r0.trans (r1.trans r2), branch_context envW _ _ _, argsW.branch _ _ _,
    (branch_other _ _ _ _ _ (by decide) (by decide)).trans byteW, ?_⟩
  have pc := branch_pc w (base + 18#64) (base + 26#64) take
  by_cases h : byte.toNat < 128 <;> simpa [take,t,q,byte,h] using pc

private theorem literal_tail {layout : Placement} {initial s : Machine} {base : Address}
    (entry : Entry layout initial base) (ctx : Context layout base initial s) (args : Args initial s)
    (pc : s.regs.get? .PC = some (base + 18#64))
    (byte : s.regs.get? .x5 = some ((virtualMemory layout initial (source initial)).zeroExtend 64))
    (small : literal layout initial) :
    ∃ t, Spine layout base initial s [event base 5 (pointer initial) (virtualMemory layout initial (source initial)),
      event base 6, event base 7] t ∧ t.regs.get? .PC = some (link initial) ∧
      t.regs.get? .x10 = some (pointer initial + BitVec.ofNat 64 (output layout initial).size) := by
  let p := pointer initial
  let b := virtualMemory layout initial (source initial)
  let u := storePost layout s (base + 22#64) p b
  have inside := output_first entry
  have envU := store_context entry ctx (base + 22#64) p b inside
  have r0 := uniform_taken_load entry ctx 5 (.inl rfl) _ _ p pc rfl (add_offset base 18 4) args.dest b byte inside
  let v := advance u (base + 24#64) .x10 (p + 1#64)
  have envV := advance_context envU (base + 24#64) .x10 (p + 1#64) rfl
  have r1 : Spine layout base initial u [event base 6] v := by
    apply uniform_linear entry envU 6 (base + 22#64) (base + 24#64) .x10 (p + 1#64) rfl (by decide)
      (store_pc _ _ _ _ _) rfl (add_offset base 22 2) rfl rfl
    intro d
    exact increment_pointer _ _ ((read_put_other _ _ _ _ (by decide)).trans
      ((storeOther _ _ _ _ _ _ (by decide) (by decide)).trans args.dest))
  obtain ⟨t, r2, pcFinal, dstFinal⟩ := return_at entry envV 7 (.inl rfl) (advance_pc _ _ _ _)
  refine ⟨t, r0.trans (r1.trans r2), pcFinal, ?_⟩
  have size : (output layout initial).size = 1 := congrArg List.length (literal_result small)
  rw [size]
  exact dstFinal.trans (advance_written _ _ _ _ (by decide))

private theorem header_branch {layout : Placement} {initial s : Machine} {base : Address}
    (entry : Entry layout initial base) (ctx : Context layout base initial s) (args : Args initial s)
    (pc : s.regs.get? .PC = some (base + 26#64)) :
    ∃ t, Spine layout base initial s [event base 8, event base 9] t ∧ Context layout base initial t ∧
      Args initial t ∧ t.regs.get? .PC = some (if (inputValue initial).toNat ≤ 55
        then base + 34#64 else base + 46#64) := by
  let u := advance s (base + 30#64) .x5 55#64
  have envU := advance_context ctx (base + 30#64) .x5 55#64 rfl
  have argsU := args.update (base + 30#64) .x5 55#64 (by decide) (by decide) (by decide)
  have r1 : Spine layout base initial s [event base 8] u := by
    apply uniform_linear entry ctx 8 (base + 26#64) (base + 30#64) .x5 55#64 rfl (by decide)
      pc rfl (add_offset base 26 4) rfl rfl
    intro d
    exact limit_header _
  let take := decide (55 < (inputValue initial).toNat)
  let t := branched u (base + 34#64) (base + 46#64) take
  have r2 : Spine layout base initial u [event base 9] t := by
    let before := put u .nextPC (base + 34#64)
    have env := envU.kept.trans (update_keeps u .nextPC (base + 34#64) rfl)
    have atPC := (read_put_other u .nextPC .PC (base + 34#64) (by decide)).trans (advance_pc _ _ _ _)
    have r5 := (read_put_other u .nextPC .x5 (base + 34#64) (by decide)).trans (advance_written _ _ _ _ (by decide))
    have r12 := (read_put_other u .nextPC .x12 (base + 34#64) (by decide)).trans argsU.len
    have even : Sail.BitVec.access (base + 30#64 + sign_extend (m := 64) 16#13) 0 = 0#1 := by
      rw [show sign_extend (m := 64) 16#13 = 16#64 from rfl, add_offset base 30 16]
      exact insn_target entry 46 (by decide) (by decide)
    apply uniform_branch_step entry envU 9 (base + 30#64) (base + 34#64) (base + 46#64) take
      (advance_pc _ _ _ _) rfl (add_offset base 30 4) rfl rfl
    intro d
    have b := branch_header (d.atState before) (base + 30#64) 55#64 (inputValue initial) 16#13 atPC r5 r12 even
      (entry.platform.profile (d.atState before) ⟨env.protectedRegisters,env.tags,env.effects,env.counter,env.choice⟩).1
    rw [show sign_extend (m := 64) 16#13 = 16#64 from rfl, add_offset base 30 16] at b
    simpa [take] using b
  refine ⟨t, r1.trans r2, branch_context envU _ _ _, argsU.branch _ _ _, ?_⟩
  have here := branch_pc u (base + 34#64) (base + 46#64) take
  by_cases h : (inputValue initial).toNat ≤ 55 <;>
    simpa [take,t,h,Nat.not_lt.mpr,Nat.lt_of_not_ge] using here

private theorem header_tail {layout : Placement} {initial s : Machine} {base : Address}
    (entry : Entry layout initial base) (ctx : Context layout base initial s) (args : Args initial s)
    (pc : s.regs.get? .PC = some (base + 26#64)) (h : ¬literal layout initial) :
    ∃ t, Spine layout base initial s ([event base 8, event base 9] ++
      headerTrace base (pointer initial) (inputValue initial) ++
      copyTrace base (pointer initial + BitVec.ofNat 64 (header (inputValue initial)).length)
        (source initial) (dataBytes layout initial)) t ∧
      t.regs.get? .PC = some (link initial) ∧
      t.regs.get? .x10 = some (pointer initial + BitVec.ofNat 64 (output layout initial).size) := by
  obtain ⟨u, checks, env, inputs, atPC⟩ := header_branch entry ctx args pc
  have emit : ∃ v, Spine layout base initial u (headerTrace base (pointer initial) (inputValue initial)) v ∧
      Context layout base initial v ∧ v.regs.get? .PC = some (base + 90#64) ∧
      v.regs.get? .x10 = some (pointer initial + BitVec.ofNat 64 (header (inputValue initial)).length) ∧
      v.regs.get? .x12 = some (inputValue initial) ∧ v.regs.get? .x11 = some (source initial) := by
    by_cases small : (inputValue initial).toNat ≤ 55
    · obtain ⟨v, run, state, pcV, ptrV, len, source⟩ :=
        short_header entry env (by simpa [small] using atPC) inputs.len inputs.dest small
      exact ⟨v, run, state, pcV, ptrV, len, source.trans inputs.src⟩
    · obtain ⟨p, lead, envP, pcP, size, ptr, stable⟩ :=
        long_start entry env (by simpa [small] using atPC) inputs.len small
      obtain ⟨v, run, state, pcV, ptrV, len, source⟩ :=
        long_finish entry envP pcP size (ptr.trans inputs.dest)
          ((stable .x12 (.inl rfl)).trans inputs.len) small
      exact ⟨v, by simpa [headerTrace, small, List.append_assoc] using lead.trans run, state, pcV, ptrV, len,
        source.trans ((stable .x11 (.inr rfl)).trans inputs.src)⟩
  obtain ⟨v, run, state, pcV, ptrV, len, src⟩ := emit
  let headCount := (header (inputValue initial)).length
  let n := (inputValue initial).toNat
  have size : (output layout initial).size = headCount + n := by
    change (result layout initial).length = _
    rw [general_result h, List.length_append, data_length]
  have count : v.regs.get? .x12 = some (BitVec.ofNat 64 n) := by simpa [n, BitVec.ofNat_toNat] using len
  obtain ⟨t, finish, ret, endPtr⟩ := copy_loop headCount 0 n entry state (by change 0 + n ≤ n; omega)
    (by rw [size]; omega) pcV count (inputValue initial).isLt (by simpa using src) (by simpa [headCount] using ptrV)
  exact ⟨t, by simpa [headCount,dataBytes,n,List.append_assoc] using checks.trans (run.trans finish),
    ret, by simpa [size] using endPtr⟩

theorem Scheduled.uniform_replay {layout : Placement} {s : Machine} {base : Address} (entry : Entry layout s base) :
    ∃ t, Spine layout base s s (callTrace layout s base) t ∧ t.regs.get? .PC = some (link s) ∧
      t.regs.get? .x10 = some (pointer s + BitVec.ofNat 64 (output layout s).size) := by
  obtain ⟨u, first, env, args, pc⟩ := input_branch entry
  by_cases one : inputValue s = 1#64
  · obtain ⟨v, test, envV, argsV, value, pcV⟩ := literal_branch entry env args (by simpa [one] using pc) one
    by_cases small : (virtualMemory layout s (source s)).toNat < 128
    · obtain ⟨t, tail, ret, out⟩ := literal_tail entry envV argsV (by simpa [small] using pcV) value ⟨one,small⟩
      exact ⟨t, by simpa [callTrace, one, small, codeView, List.append_assoc] using first.trans (test.trans tail),
        ret, out⟩
    · obtain ⟨t, tail, ret, out⟩ := header_tail entry envV argsV (by simpa [small] using pcV) (fun h => small h.2)
      exact ⟨t, by simpa [callTrace, one, small, codeView, List.append_assoc] using first.trans (test.trans tail),
        ret, out⟩
  · obtain ⟨t, tail, ret, out⟩ := header_tail entry env args (by simpa [one] using pc) (fun h => one h.1)
    exact ⟨t, by simpa [callTrace, one, List.append_assoc] using first.trans tail, ret, out⟩

theorem replay_registers {layout : Placement} {s : Machine} {base : Address} (entry : Entry layout s base) :
    ∃ t, RegisterRun layout base s (callTrace layout s base) t ∧ t.regs.get? .PC = some (link s) ∧
      t.regs.get? .x10 = some (pointer s + BitVec.ofNat 64 (output layout s).size) := by
  obtain ⟨t,run,ret,ptr⟩ := Scheduled.uniform_replay entry
  exact ⟨t,run.serial,ret,ptr⟩

theorem replay {layout : Placement} {s : Machine} {base : Address} (entry : Entry layout s base) :
    ∃ t, Retires layout base s (callTrace layout s base) t ∧ t.regs.get? .PC = some (link s) ∧
      t.regs.get? .x10 = some (pointer s + BitVec.ofNat 64 (output layout s).size) := by
  obtain ⟨t, run, ret, ptr⟩ := replay_registers entry
  exact ⟨t,run.retires,ret,ptr⟩

end Discv5.RLPBytes.RISCV64
