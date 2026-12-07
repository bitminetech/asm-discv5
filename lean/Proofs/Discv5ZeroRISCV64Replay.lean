import Proofs.Discv5ZeroRISCV64

namespace Discv5.Zero.RISCV64

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM Discv5.RISCV64.LinkedFetch
open Discv5.LoadBE.RISCV64 (Site Machine)
open Discv5.StoreBE.RISCV64 (Placement executeScalar pointer link virtualMemory patchRAM run_inc)

attribute [local simp] read_put read_put_other

def advance (s : Machine) (next : Address) : Machine :=
  put (put s .nextPC next) .PC next

def update (s : Machine) (next : Address) (r : Register) (v : RegisterType r) : Machine :=
  put (put (put s .nextPC next) r v) .PC next

def zeroByte (s : Machine) (next physical : Address) : Machine :=
  put (patchRAM (put s .nextPC next) physical 0) .PC next

def jump (s : Machine) (fall next : Address) : Machine :=
  put (put (put s .nextPC fall) .nextPC next) .PC next

theorem advance_keeps (s : Machine) (pc : Address) : Kept s (advance s pc) :=
  (put_keeps _ .nextPC _ rfl).trans (put_keeps _ .PC _ rfl)

theorem update_keeps (s : Machine) (pc : Address) (r : Register) (v : RegisterType r)
    (allowed : WritableRegister r = true) : Kept s (update s pc r v) :=
  (put_keeps _ .nextPC _ rfl).trans ((put_keeps _ r _ allowed).trans (put_keeps _ .PC _ rfl))

theorem zero_keeps (s : Machine) (pc physical : Address) : Kept s (zeroByte s pc physical) :=
  (put_keeps _ .nextPC _ rfl).trans ((write_keeps _ physical 0).trans (put_keeps _ .PC _ rfl))

theorem jump_keeps (s : Machine) (fall next : Address) : Kept s (jump s fall next) :=
  (put_keeps _ .nextPC _ rfl).trans ((put_keeps _ .nextPC _ rfl).trans (put_keeps _ .PC _ rfl))

def LoadedFrame (layout : Placement) (ordinary : Address → Prop) (base : Address)
    (initial current : Machine) : Prop :=
  Kept initial current ∧ RAMFrame ordinary initial current ∧ CodeLoaded layout current base

theorem LoadedFrame.same {layout : Placement} {ordinary : Address → Prop} {base : Address}
    {initial s t : Machine} (frame : LoadedFrame layout ordinary base initial s)
    (kept : Kept s t) (same : t.mem = s.mem) : LoadedFrame layout ordinary base initial t := by
  refine ⟨frame.1.trans kept, frame.2.1.trans (RAMFrame.same same), ?_⟩
  intro i hi
  change (t.mem[(layout.physical (base + BitVec.ofNat 64 i)).toNat]?).getD 0 = _
  rw [same]
  exact frame.2.2 i hi

theorem LoadedFrame.store {layout : Placement} {ordinary : Address → Prop} {base : Address}
    {initial s : Machine} {p : Address} (entry : Entry layout ordinary base initial)
    (frame : LoadedFrame layout ordinary base initial s) (owned : (output initial).Contains p)
    (next : Address) : LoadedFrame layout ordinary base initial (zeroByte s next (layout.physical p)) := by
  refine ⟨frame.1.trans (zero_keeps s next _), frame.2.1.trans (RAMFrame.insert (entry.env.ordinaryOutput p owned) 0), ?_⟩
  intro i hi
  have aperture : i < (code base).size := by
    change i < 14 at hi
    change i < 16
    omega
  have protectedAddr := offset_in_region entry.codeValid aperture
  have different := entry.env.disjoint _ _ protectedAddr owned
  have differentNat : (layout.physical (base + BitVec.ofNat 64 i)).toNat ≠ (layout.physical p).toNat :=
    fun eq => different (BitVec.eq_of_toNat_eq eq)
  change ((s.mem.insert (layout.physical p).toNat 0)[(layout.physical
    (base + BitVec.ofNat 64 i)).toNat]?).getD 0 = _
  rw [Std.ExtHashMap.getElem?_insert]
  simpa [differentNat, Ne.symm differentNat] using frame.2.2 i hi

private theorem even_offset (base : Address) (aligned : base.toNat % 4 = 0)
    (off : Nat) (even : off % 2 = 0) : Sail.BitVec.access (base + BitVec.ofNat 64 off) 0 = 0#1 := by
  apply halfword_aligned_of_toNat
  simp only [BitVec.toNat_add, BitVec.toNat_ofNat]
  rw [Nat.mod_mod_of_dvd _ (by decide : 2 ∣ 2 ^ 64)]
  omega

theorem Retires.append {base continuation : Address} {s t u : Machine} {left right : List Access}
    (first : Retires base continuation s left t) (second : Retires base continuation t right u) :
    Retires base continuation s (left ++ right) u := by
  induction first with
  | done => exact second
  | next _ member pc internal fetched decoded retired kept _ ih =>
    exact .next _ member pc internal fetched decoded retired kept (ih second)

private theorem scoped_step {layout : Placement} {ordinary : Address → Prop} {base : Address}
    {initial s middle t : Machine} (entry : Entry layout ordinary base initial)
    (frame : LoadedFrame layout ordinary base initial s)
    (i : Fin 6) (pc fall next : Address)
    (location : pc = base + BitVec.ofNat 64 (siteAt i).offset)
    (atPC : s.regs.get? .PC = some pc)
    (fallPC : fall = pc + BitVec.ofNat 64 (siteAt i).encoding.width)
    (executed : (executeScalar (siteAt i).scalar).run (put s .nextPC fall) = .ok (.Retire_Success ()) middle)
    (atNext : middle.regs.get? .nextPC = some next) (finished : t = put middle .PC next)
    (kept : Kept s t) :
    Retires base (link initial) s [observe base (pointer s) (siteAt i)] t := by
  have retired := retire_site (siteMember i) pc next atPC (by rwa [← fallPC]) atNext
  rw [← finished] at retired
  have actual : s.regs.get? .PC = some (base + BitVec.ofNat 64 (siteAt i).offset) := location ▸ atPC
  have internal : s.regs.get? .PC ≠ some (link initial) := by
    intro reached
    have off : (siteAt i).offset < (code base).size := by
      have fits := (geometry (siteMember i)).2.1
      change (siteAt i).offset + 2 ≤ 16 at fits
      change (siteAt i).offset < 16
      omega
    have codeSite := offset_in_region entry.codeValid off
    exact entry.returnSeparate ((Option.some.inj (actual.symm.trans reached)) ▸ codeSite)
  exact fetched_transition entry.env frame.1 frame.2.1 frame.2.2 entry.aligned entry.codeValid
    (siteMember i) actual internal retired kept

inductive StatePath (base continuation : Address) :
    Machine → List Access → List Machine → Machine → Prop where
  | done (s : Machine) : StatePath base continuation s [] [] s
  | next {s middle t : Machine} {event : Access} {events : List Access} {states : List Machine} :
      Retires base continuation s [event] middle →
      StatePath base continuation middle events states t →
      StatePath base continuation s (event :: events) (middle :: states) t

theorem StatePath.erase {base continuation : Address} {s t : Machine} {trace : List Access}
    {states : List Machine} (path : StatePath base continuation s trace states t) :
    Retires base continuation s trace t := by
  induction path with
  | done => exact .done _
  | next step _ ih => exact step.append ih

theorem StatePath.append {base continuation : Address} {s m t : Machine} {xs ys : List Access}
    {left right : List Machine} (first : StatePath base continuation s xs left m)
    (rest : StatePath base continuation m ys right t) :
    StatePath base continuation s (xs ++ ys) (left ++ right) t := by
  induction first with
  | done => exact rest
  | next step _ ih => exact .next step (ih rest)

def roundStates (layout : Placement) (base p n : Address) (s : Machine) : List Machine :=
  let b := advance s (base + 2)
  let c := zeroByte b (base + 6) (layout.physical p)
  let d := update c (base + 8) .x10 (p + 1)
  let e := update d (base + 10) .x11 (n - 1)
  [b, c, d, e, jump e (base + 12) base]

def roundEnd (layout : Placement) (base p n : Address) (s : Machine) : Machine :=
  (roundStates layout base p n s).getLastD s

def finishStates (base continuation : Address) (s : Machine) : List Machine :=
  let middle := jump s (base + 2) (base + 12)
  [middle, jump middle (base + 14) continuation]

def plan (layout : Placement) (base continuation p : Address) : Nat → Machine → List Machine
  | 0, s => finishStates base continuation s
  | n + 1, s =>
    let count := BitVec.ofNat 64 (n + 1)
    roundStates layout base p count s ++ plan layout base continuation (p + 1) n (roundEnd layout base p count s)

structure RoundResult (layout : Placement) (ordinary : Address → Prop) (base : Address)
    (initial s : Machine) (p n : Address) where
  replay : StatePath base (link initial) s (round base p) (roundStates layout base p n s) (roundEnd layout base p n s)
  frame : LoadedFrame layout ordinary base initial (roundEnd layout base p n s)
  atLoop : (roundEnd layout base p n s).regs.get? .PC = some base
  ptr : (roundEnd layout base p n s).regs.get? .x10 = some (p + 1)
  rem : (roundEnd layout base p n s).regs.get? .x11 = some (n - 1)
  wrote : (roundEnd layout base p n s).mem = (patchRAM s (layout.physical p) 0).mem

private theorem zero_branch {layout : Placement} {ordinary : Address → Prop} {base : Address}
    {initial s : Machine} (entry : Entry layout ordinary base initial)
    (frame : LoadedFrame layout ordinary base initial s) {n : Address}
    (atPC : s.regs.get? .PC = some base) (counter : s.regs.get? .x11 = some n)
    (nonzero : n ≠ 0#64) :
    Retires base (link initial) s [observe base (pointer s) (siteAt 0)] (advance s (base + 2)) := by
  apply scoped_step entry frame 0 base (base + 2) (base + 2)
    (by simp [siteAt, sites]) atPC rfl _ (read_put _ _ _) rfl (advance_keeps _ _)
  let ready := put s .nextPC (base + 2)
  have effects := run_branch ready base n
    (by simpa (disch := decide) [ready] using atPC)
    (by simpa (disch := decide) [ready] using counter)
    (even_offset base entry.aligned 12 (by decide))
    (entry.env.profile ready (frame.1.trans (put_keeps _ .nextPC _ rfl))).1
  rwa [if_neg nonzero] at effects

private theorem zero_store {layout : Placement} {ordinary : Address → Prop} {base : Address}
    {initial s : Machine} (entry : Entry layout ordinary base initial)
    (frame : LoadedFrame layout ordinary base initial s) {p : Address}
    (atPC : s.regs.get? .PC = some (base + 2)) (ptr : s.regs.get? .x10 = some p)
    (owned : (output initial).Contains p) :
    Retires base (link initial) s [observe base p (siteAt 1)] (zeroByte s (base + 6) (layout.physical p)) := by
  have pointerEq : pointer s = p := by simp [pointer, ptr]
  have step : Retires base (link initial) s [observe base (pointer s) (siteAt 1)]
      (zeroByte s (base + 6) (layout.physical p)) := by
    apply scoped_step entry frame 1 (base + 2) (base + 6) (base + 6)
      rfl atPC (by rw [BitVec.add_assoc]; rfl) _ (by simp [patchRAM]) rfl (zero_keeps _ _ _)
    let ready := put s .nextPC (base + 6)
    have readyFrame := frame.1.trans (put_keeps s .nextPC (base + 6) rfl)
    apply run_store_zero (entry.env.storeRAM ready readyFrame frame.2.1 p owned)
    simpa (disch := decide) [ready] using ptr
  rwa [pointerEq] at step

private theorem step_increment {layout : Placement} {ordinary : Address → Prop} {base : Address}
    {initial s : Machine} (entry : Entry layout ordinary base initial)
    (frame : LoadedFrame layout ordinary base initial s) {p : Address}
    (pc : s.regs.get? .PC = some (base + 6)) (ptr : s.regs.get? .x10 = some p) :
    Retires base (link initial) s [observe base (pointer s) (siteAt 2)]
      (update s (base + 8) .x10 (p + 1)) := by
  apply scoped_step entry frame 2 (base + 6) (base + 8) (base + 8)
    rfl pc (by rw [BitVec.add_assoc]; rfl) _ (by simp (disch := decide)) rfl (update_keeps _ _ _ _ rfl)
  apply run_inc
  simpa (disch := decide) using ptr

private theorem step_decrement {layout : Placement} {ordinary : Address → Prop} {base : Address}
    {initial s : Machine} (entry : Entry layout ordinary base initial)
    (frame : LoadedFrame layout ordinary base initial s) {n : Address}
    (pc : s.regs.get? .PC = some (base + 8)) (counter : s.regs.get? .x11 = some n) :
    Retires base (link initial) s [observe base (pointer s) (siteAt 3)]
      (update s (base + 10) .x11 (n - 1)) := by
  apply scoped_step entry frame 3 (base + 8) (base + 10) (base + 10)
    rfl pc (by rw [BitVec.add_assoc]; rfl) _ (by simp (disch := decide)) rfl (update_keeps _ _ _ _ rfl)
  apply run_decrement
  simpa (disch := decide) using counter

private theorem step_jump {layout : Placement} {ordinary : Address → Prop} {base : Address}
    {initial s : Machine} (entry : Entry layout ordinary base initial)
    (frame : LoadedFrame layout ordinary base initial s) (pc : s.regs.get? .PC = some (base + 10)) :
    Retires base (link initial) s [observe base (pointer s) (siteAt 4)] (jump s (base + 12) base) := by
  apply scoped_step entry frame 4 (base + 10) (base + 12) base
    rfl pc (by rw [BitVec.add_assoc]; rfl) _ (read_put _ _ _) rfl (jump_keeps _ _ _)
  let ready := put s .nextPC (base + 12)
  have target : base + 10 - 10#64 = base := BitVec.add_sub_cancel _ _
  have aligned : Sail.BitVec.access (base + 10 - 10#64) 0 = 0#1 := by
    rw [target]
    simpa using even_offset base entry.aligned 0 (by decide)
  have effect := run_jump_back ready (base + 10) (base + 12)
    (by simpa (disch := decide) [ready] using pc) (read_put _ _ _) aligned
    (entry.env.profile ready (frame.1.trans (put_keeps _ .nextPC _ rfl))).1
  rwa [target] at effect

set_option maxHeartbeats 800000 in
theorem iteration {layout : Placement} {ordinary : Address → Prop} {base : Address}
    {initial s : Machine} (entry : Entry layout ordinary base initial)
    (frame : LoadedFrame layout ordinary base initial s) {p n : Address}
    (atPC : s.regs.get? .PC = some base) (ptr : s.regs.get? .x10 = some p)
    (counter : s.regs.get? .x11 = some n) (nonzero : n ≠ 0#64)
    (owned : (output initial).Contains p) : Nonempty (RoundResult layout ordinary base initial s p n) := by
  let b := advance s (base + 2)
  let c := zeroByte b (base + 6) (layout.physical p)
  let d := update c (base + 8) .x10 (p + 1)
  let e := update d (base + 10) .x11 (n - 1)
  let f := jump e (base + 12) base
  have frameB : LoadedFrame layout ordinary base initial b := frame.same (advance_keeps _ _) rfl
  have frameC : LoadedFrame layout ordinary base initial c := frameB.store entry owned (base + 6)
  have frameD : LoadedFrame layout ordinary base initial d := frameC.same (update_keeps _ _ _ _ rfl) rfl
  have frameE : LoadedFrame layout ordinary base initial e := frameD.same (update_keeps _ _ _ _ rfl) rfl
  have frameF : LoadedFrame layout ordinary base initial f := frameE.same (jump_keeps _ _ _) rfl
  have bPtr : b.regs.get? .x10 = some p := by simpa (disch := decide) [b, advance] using ptr
  have cPtr : c.regs.get? .x10 = some p := by simpa (disch := decide) [c, zeroByte, patchRAM] using bPtr
  have dCount : d.regs.get? .x11 = some n := by
    simpa (disch := decide) [d, c, b, update, zeroByte, patchRAM, advance] using counter
  have s0 := zero_branch entry frame atPC counter nonzero
  have s1 := zero_store entry frameB (read_put _ _ _) bPtr owned
  have s2 := step_increment entry frameC (read_put _ _ _) cPtr
  have s3 := step_decrement entry frameD (read_put _ _ _) dCount
  have s4 := step_jump entry frameE (read_put _ _ _)
  refine ⟨⟨?_, frameF, read_put _ _ _, ?_, ?_, rfl⟩⟩
  · exact .next s0 (.next s1 (.next s2 (.next s3 (.next s4 (.done _)))))
  · change f.regs.get? .x10 = _
    simp (disch := decide) [f, e, d, jump, update]
  · change f.regs.get? .x11 = _
    simp (disch := decide) [f, e, jump, update]

private theorem take_exit {layout : Placement} {ordinary : Address → Prop} {base : Address}
    {initial s : Machine} (entry : Entry layout ordinary base initial)
    (frame : LoadedFrame layout ordinary base initial s)
    (pc : s.regs.get? .PC = some base) (empty : s.regs.get? .x11 = some 0#64) :
    Retires base (link initial) s [observe base 0 (siteAt 0)] (jump s (base + 2) (base + 12)) := by
  change Retires base (link initial) s [observe base (pointer s) (siteAt 0)] _
  apply scoped_step entry frame 0 base (base + 2) (base + 12)
    (by simp [siteAt, sites]) pc rfl _ (read_put _ _ _) rfl (jump_keeps _ _ _)
  let ready := put s .nextPC (base + 2)
  have effects := run_branch ready base 0#64
    (by simpa (disch := decide) [ready] using pc)
    (by simpa (disch := decide) [ready] using empty)
    (even_offset base entry.aligned 12 (by decide))
    (entry.env.profile ready (frame.1.trans (put_keeps _ .nextPC _ rfl))).1
  exact (by simpa only [if_pos rfl] using effects)

private theorem take_return {layout : Placement} {ordinary : Address → Prop} {base : Address}
    {initial s : Machine} (entry : Entry layout ordinary base initial)
    (frame : LoadedFrame layout ordinary base initial s) (pc : s.regs.get? .PC = some (base + 12)) :
    Retires base (link initial) s [observe base 0 (siteAt 5)] (jump s (base + 14) (link initial)) := by
  change Retires base (link initial) s [observe base (pointer s) (siteAt 5)] _
  apply scoped_step entry frame 5 (base + 12) (base + 14) (link initial)
    rfl pc (by rw [BitVec.add_assoc]; rfl) _ (read_put _ _ _) rfl (jump_keeps _ _ _)
  let ready := put s .nextPC (base + 14)
  have p := entry.env.profile ready (frame.1.trans (put_keeps _ .nextPC _ rfl))
  have linkActive : ready.regs.get? .x1 = some (link initial) := by
    rw [show ready.regs.get? .x1 = s.regs.get? .x1 from read_put_other _ _ _ _ (by decide), frame.1.regs .x1 rfl]
    exact entry.returnReg
  exact run_link_return ready (link initial) (base + 14) linkActive (read_put _ _ _) entry.returnAligned p.1 p.2

theorem finish {layout : Placement} {ordinary : Address → Prop} {base : Address}
    {initial s : Machine} (entry : Entry layout ordinary base initial)
    (frame : LoadedFrame layout ordinary base initial s)
    (pc : s.regs.get? .PC = some base) (empty : s.regs.get? .x11 = some 0#64) :
    let t := jump (jump s (base + 2) (base + 12)) (base + 14) (link initial)
    StatePath base (link initial) s (done base) (finishStates base (link initial) s) t ∧
      Kept s t ∧ t.mem = s.mem ∧
      t.regs.get? .PC = some (link initial) ∧ t.regs.get? .x10 = s.regs.get? .x10 ∧
      t.regs.get? .x11 = some 0#64 := by
  let middle := jump s (base + 2) (base + 12)
  let final := jump middle (base + 14) (link initial)
  have stepped := take_exit entry frame pc empty
  have kept : Kept s middle := jump_keeps _ _ _
  have returned := take_return entry (frame.same kept rfl) (read_put _ _ _)
  change StatePath base (link initial) s (done base) (finishStates base (link initial) s) final ∧ Kept s final ∧ _
  refine ⟨.next stepped (.next returned (.done _)), kept.trans (jump_keeps _ _ _), rfl, read_put _ _ _, ?_, ?_⟩
  · simp (disch := decide) [jump]
  · simpa (disch := decide) [final, middle, jump] using empty

private theorem fill_mem_congr (layout : Placement) {s t : Machine} (mem : s.mem = t.mem)
    (p : Address) (n : Nat) : (fill layout s p n).mem = (fill layout t p n).mem := by
  induction n generalizing s t p with
  | zero => exact mem
  | succ n ih =>
    change (fill layout (patchRAM s (layout.physical p) 0) (p + 1) n).mem =
      (fill layout (patchRAM t (layout.physical p) 0) (p + 1) n).mem
    apply ih
    simp [patchRAM, mem]

set_option maxHeartbeats 800000 in
theorem fill_call {layout : Placement} {ordinary : Address → Prop} {base : Address}
    {initial s : Machine} (entry : Entry layout ordinary base initial)
    (frame : LoadedFrame layout ordinary base initial s) (p : Address) (n : Nat)
    (fit : n < 2 ^ 64) (atPC : s.regs.get? .PC = some base)
    (ptr : s.regs.get? .x10 = some p) (counter : s.regs.get? .x11 = some (BitVec.ofNat 64 n))
    (leased : Span (output initial) p n) :
    ∃ t, StatePath base (link initial) s (publicTrace base p n) (plan layout base (link initial) p n s) t ∧
      Kept initial t ∧ RAMFrame ordinary initial t ∧ t.mem = (fill layout s p n).mem ∧
      t.regs.get? .PC = some (link initial) ∧ t.regs.get? .x11 = some 0#64 ∧
      t.regs.get? .x10 = some (p + BitVec.ofNat 64 n) := by
  induction n generalizing s p with
  | zero =>
    obtain ⟨run, kept, mem, pc, advanced, count⟩ := finish entry frame atPC counter
    refine ⟨_, run, frame.1.trans kept, frame.2.1.trans (RAMFrame.same mem), mem, pc, count, ?_⟩
    rw [advanced, ptr]
    simp
  | succ n ih =>
    have positive : BitVec.ofNat 64 (n + 1) ≠ 0#64 := by
      intro h
      have value := congrArg BitVec.toNat h
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt fit] at value
      contradiction
    have owned : (output initial).Contains p := by simpa using leased 0 (by omega)
    obtain ⟨step⟩ := iteration entry frame atPC ptr counter positive owned
    have countEq : BitVec.ofNat 64 (n + 1) - 1#64 = BitVec.ofNat 64 n := by
      rw [BitVec.ofNat_add]
      exact BitVec.add_sub_cancel _ _
    have tailLease (i : Nat) (hi : i < n) : (output initial).Contains (p + 1 + BitVec.ofNat 64 i) := by
      change (output initial).Contains (p + BitVec.ofNat 64 1 + BitVec.ofNat 64 i)
      rw [address_offset]
      exact leased (1 + i) (by omega)
    obtain ⟨t, rest, kept, ram, mem, pc, zero, advanced⟩ :=
      ih step.frame (p + 1) (by omega) step.atLoop step.ptr (countEq ▸ step.rem) tailLease
    refine ⟨t, step.replay.append rest, kept, ram, ?_, pc, zero, ?_⟩
    · rw [mem]
      exact fill_mem_congr layout step.wrote (p + 1) n
    · rw [advanced]
      congr 1
      change p + BitVec.ofNat 64 1 + BitVec.ofNat 64 n = _
      rw [address_offset, Nat.add_comm 1 n]

end Discv5.Zero.RISCV64
