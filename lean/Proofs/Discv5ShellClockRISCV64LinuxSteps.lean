import Requirements.Discv5ShellClockRISCV64Linux
import Proofs.Discv5ShellClockRISCV64Linux
import Proofs.Discv5ShellNowLinuxRISCV64Trap
import Proofs.RISCV64LinkedFetch

namespace Discv5.ShellClock.RISCV64.Linux

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM Discv5.RISCV64.LinkedFetch
open Discv5.LoadBE.RISCV64 (Machine Site)

set_option linter.unusedSimpArgs false

theorem Kept.refl (s : Machine) : Kept s s := ⟨fun _ _ => rfl, rfl, rfl, rfl, rfl⟩

theorem Kept.trans {s t u : Machine} (a : Kept s t) (b : Kept t u) : Kept s u :=
  ⟨fun r h => (b.registers r h).trans (a.registers r h), b.tags.trans a.tags, b.output.trans a.output,
    b.counter.trans a.counter, b.choice.trans a.choice⟩

theorem putKeeps (s : Machine) (r : Register) (v : RegisterType r) (scratch : volatile r = true) :
    Kept s (put s r v) := by
  refine ⟨?_, rfl, rfl, rfl, rfl⟩
  intro other preserved
  apply read_put_other
  intro eq
  subst other
  simp [scratch] at preserved

theorem Stable.refl (p : Placement) (base : Address) (s : Machine) : Stable p base s s :=
  ⟨⟨Kept.refl s, MetadataFrame.refl _ _⟩, fun _ _ => rfl⟩

theorem Stable.trans {p : Placement} {base : Address} {s t u : Machine}
    (a : Stable p base s t) (b : Stable p base t u) : Stable p base s u :=
  ⟨⟨a.1.1.trans b.1.1, a.1.2.trans b.1.2⟩, fun v live => (b.2 v live).trans (a.2 v live)⟩

theorem stable_same {p : Placement} {base : Address} {s t : Machine}
    (kept : Kept s t) (same : t.mem = s.mem) : Stable p base s t :=
  ⟨⟨kept, MetadataFrame.same same⟩, fun a _ => congrArg (fun mem => mem[(p.backing a).toNat]?) same⟩

theorem putStable {p : Placement} {base : Address} (s : Machine)
    (r : Register) (v : RegisterType r) (scratch : volatile r = true) :
    Stable p base s (put s r v) := stable_same (putKeeps s r v scratch) rfl

theorem GPR.run_read (s : Machine) (r : GPR) (v : Address) (h : r.read s = some v) :
    (rX_bits (.Regidx r.number)).run s = .ok v s := by
  cases r
  · have eq : (0 : Address) = v := Option.some.inj h
    subst v
    rfl
  case ra =>
    have known : s.regs.get? .x1 = some v := h
    simp [GPR.number, rX_bits, rX, Sail.BitVec.toNatInt, regval_from_reg,
      Discv5.RISCV64.LinuxRAM.run_read s .x1 v known]
  case stack =>
    have known : s.regs.get? .x2 = some v := h
    simp [GPR.number, rX_bits, rX, Sail.BitVec.toNatInt, regval_from_reg,
      Discv5.RISCV64.LinuxRAM.run_read s .x2 v known]
  case t0 =>
    have known : s.regs.get? .x5 = some v := h
    simp [GPR.number, rX_bits, rX, Sail.BitVec.toNatInt, regval_from_reg,
      Discv5.RISCV64.LinuxRAM.run_read s .x5 v known]
  case t1 =>
    have known : s.regs.get? .x6 = some v := h
    simp [GPR.number, rX_bits, rX, Sail.BitVec.toNatInt, regval_from_reg,
      Discv5.RISCV64.LinuxRAM.run_read s .x6 v known]
  case t2 =>
    have known : s.regs.get? .x7 = some v := h
    simp [GPR.number, rX_bits, rX, Sail.BitVec.toNatInt, regval_from_reg,
      Discv5.RISCV64.LinuxRAM.run_read s .x7 v known]
  case s1 =>
    have known : s.regs.get? .x9 = some v := h
    simp [GPR.number, rX_bits, rX, Sail.BitVec.toNatInt, regval_from_reg,
      Discv5.RISCV64.LinuxRAM.run_read s .x9 v known]
  case a0 =>
    have known : s.regs.get? .x10 = some v := h
    simp [GPR.number, rX_bits, rX, Sail.BitVec.toNatInt, regval_from_reg,
      Discv5.RISCV64.LinuxRAM.run_read s .x10 v known]
  case a1 =>
    have known : s.regs.get? .x11 = some v := h
    simp [GPR.number, rX_bits, rX, Sail.BitVec.toNatInt, regval_from_reg,
      Discv5.RISCV64.LinuxRAM.run_read s .x11 v known]
  case a2 =>
    have known : s.regs.get? .x12 = some v := h
    simp [GPR.number, rX_bits, rX, Sail.BitVec.toNatInt, regval_from_reg,
      Discv5.RISCV64.LinuxRAM.run_read s .x12 v known]
  case a7 =>
    have known : s.regs.get? .x17 = some v := h
    simp [GPR.number, rX_bits, rX, Sail.BitVec.toNatInt, regval_from_reg,
      Discv5.RISCV64.LinuxRAM.run_read s .x17 v known]
  case s2 =>
    have known : s.regs.get? .x18 = some v := h
    simp [GPR.number, rX_bits, rX, Sail.BitVec.toNatInt, regval_from_reg,
      Discv5.RISCV64.LinuxRAM.run_read s .x18 v known]
  case s3 =>
    have known : s.regs.get? .x19 = some v := h
    simp [GPR.number, rX_bits, rX, Sail.BitVec.toNatInt, regval_from_reg,
      Discv5.RISCV64.LinuxRAM.run_read s .x19 v known]
  case s4 =>
    have known : s.regs.get? .x20 = some v := h
    simp [GPR.number, rX_bits, rX, Sail.BitVec.toNatInt, regval_from_reg,
      Discv5.RISCV64.LinuxRAM.run_read s .x20 v known]
  case s5 =>
    have known : s.regs.get? .x21 = some v := h
    simp [GPR.number, rX_bits, rX, Sail.BitVec.toNatInt, regval_from_reg,
      Discv5.RISCV64.LinuxRAM.run_read s .x21 v known]
  case s6 =>
    have known : s.regs.get? .x22 = some v := h
    simp [GPR.number, rX_bits, rX, Sail.BitVec.toNatInt, regval_from_reg,
      Discv5.RISCV64.LinuxRAM.run_read s .x22 v known]

theorem GPR.run_write (s : Machine) (r : GPR) (v : Address) :
    (wX_bits (.Regidx r.number) v).run s = .ok () (r.write s v) := by cases r <;> rfl

theorem GPR.write_mem (s : Machine) (r : GPR) (v : Address) :
    (r.write s v).mem = s.mem := by cases r <;> rfl

theorem GPR.write_next (s : Machine) (r : GPR) (v : Address) :
    (r.write s v).regs.get? .nextPC = s.regs.get? .nextPC := by
  cases r
  · rfl
  all_goals apply read_put_other <;> decide

theorem GPR.write_keeps (s : Machine) (r : GPR) (v : Address) : Kept s (r.write s v) := by
  cases r
  · exact Kept.refl _
  all_goals apply putKeeps <;> decide

theorem agrees_write {s : Machine} {rf : Registers} (known : agrees s rf) (r : GPR) (v : Address) :
    agrees (r.write s v) (setReg rf r v) := by
  intro i
  have old := known i
  by_cases same : i = r
  · subst i
    cases r
    · exact known .zero
    all_goals simp [GPR.read, GPR.write, setReg, read_put]
  · have value : setReg rf r v i = rf i := by simp [setReg, same]
    rw [value]
    cases r <;> cases i
    all_goals first
      | exact (same rfl).elim
      | exact old
      | simp only [GPR.read, GPR.write] at old ⊢
        rw [read_put_other _ _ _ _ (by decide)]
        exact old

theorem putPC_agrees {s : Machine} {rf : Registers} (known : agrees s rf) (v : Address) :
    agrees (put s .PC v) rf := by
  intro r
  have h := known r
  cases r
  · exact h
  all_goals
    simp only [GPR.read] at h ⊢
    rw [read_put_other _ _ _ _ (by decide)]
    exact h

theorem putNext_agrees {s : Machine} {rf : Registers} (known : agrees s rf) (v : Address) :
    agrees (put s .nextPC v) rf := by
  intro r
  have h := known r
  cases r
  · exact h
  all_goals
    simp only [GPR.read] at h ⊢
    rw [read_put_other _ _ _ _ (by decide)]
    exact h

theorem GPR.read_nextPC (s : Machine) (r : GPR) (v : Address) :
    r.read (put s .nextPC v) = r.read s := by
  cases r
  · rfl
  all_goals apply read_put_other <;> decide

theorem GPR.read_PC (s : Machine) (r : GPR) (v : Address) :
    r.read (put s .PC v) = r.read s := by
  cases r
  · rfl
  all_goals apply read_put_other <;> decide

theorem GPR.read_own (s : Machine) (r : GPR) (v : Address) (regular : r ≠ .zero) :
    r.read (r.write s v) = some v := by
  cases r
  · exact (regular rfl).elim
  all_goals simp only [GPR.read, GPR.write]; apply read_put

set_option maxHeartbeats 1200000 in
theorem GPR.read_other (s : Machine) (r q : GPR) (v : Address) (different : r ≠ q) :
    q.read (r.write s v) = q.read s := by
  cases r <;> cases q
  all_goals
    first
    | exact (different rfl).elim
    | simp only [GPR.read, GPR.write]; rw [read_put_other _ _ _ _ (by decide)]
    | rfl

theorem site_listed (i : Slot) : siteAt i ∈ sites := List.getElem_mem (by exact i.isLt)

private instance (i : Slot) : Decidable (ValidSite imageBytes 76 (siteAt i)) := by
  unfold ValidSite
  cases (siteAt i).encoding <;> infer_instance

theorem site_geometry (i : Slot) : ValidSite imageBytes 76 (siteAt i) :=
  (by decide +kernel : ∀ i : Slot, ValidSite imageBytes 76 (siteAt i)) i

theorem site_offset (i : Slot) : (siteAt i).offset < 76 :=
  Nat.lt_of_lt_of_le (show (siteAt i).offset < (siteAt i).offset + 2 by omega) (site_geometry i).2.1

theorem site_halfword {base : Address} (align : base.toNat % 4 = 0) (i : Slot) :
    Sail.BitVec.access (sitePC base i) 0 = 0#1 := by
  apply halfword_aligned_of_toNat
  change (base + BitVec.ofNat 64 (siteAt i).offset).toNat % 2 = 0
  have tiny : (siteAt i).offset < 2^64 := by have := site_offset i; omega
  rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt tiny,
    Nat.mod_mod_of_dvd _ (by decide : 2 ∣ 2^64)]
  have even := (site_geometry i).2.2.1
  omega

structure Cursor (place : Placement) (initial : Machine) (i : Slot) (rf : Registers) (s : Machine) : Prop where
  stable : Stable place (pc initial) initial s
  known : agrees s rf
  atPC : s.regs.get? .PC = some (sitePC (pc initial) i)

theorem Cursor.inside {p : Placement} {initial s : Machine} {i : Slot} {rf : Registers}
    (entry : Entry p initial) (live : Cursor p initial i rf s) : pc s ≠ link initial := by
  have inCode : (code (pc initial)).Contains (sitePC (pc initial) i) :=
    offset_in_region entry.codeExtent (site_offset i)
  have known : pc s = sitePC (pc initial) i := by simp only [pc, live.atPC, Option.getD_some]
  intro stop
  exact entry.returnOutside (Or.inl ((known.symm.trans stop) ▸ inCode))

theorem live_fetch {p : Placement} {initial s : Machine} (entry : Entry p initial) (i : Slot)
    (stable : Stable p (pc initial) initial s) (here : s.regs.get? .PC = some (sitePC (pc initial) i)) :
    (fetch ()).run s = .ok (siteAt i).encoding.fetchResult s ∧
    (siteAt i).encoding.decode.run s = .ok (siteAt i).instr s := by
  obtain ⟨compressed, landingPads, _, _⟩ := entry.boundary.profile s stable.1
  refine ⟨fetch_site entry.codeExtent entry.alignment entry.image compressed ?_ (site_geometry i) here,
    decoded_with_extensions s compressed landingPads (site_listed i)⟩
  intro a w width spans
  exact (entry.boundary.fetch s stable.1 a w width (Or.inl spans)
    (fun j fit => stable.2 _ (Or.inl (spans j fit)))).ordinary

theorem exec_scalar_of_site {site : Site} (member : site ∈ sites) :
    executeLeaf site.instr = executeScalar site.scalar := by
  simp only [sites, List.mem_cons, List.not_mem_nil, or_false] at member
  repeat' rcases member with rfl | member
  all_goals rfl

def straight (base : Address) (i : Slot) : Address :=
  sitePC base i + BitVec.ofNat 64 (siteAt i).encoding.width

theorem straight_to (base : Address) (i j : Slot)
    (adjacent : (siteAt i).offset + (siteAt i).encoding.width = (siteAt j).offset) :
    straight base i = sitePC base j := by
  unfold straight sitePC
  rw [BitVec.add_assoc, ← BitVec.ofNat_add, adjacent]

theorem retire_at {s updated : Machine} (base : Address) (i : Slot) (target : Address)
    (atPC : s.regs.get? .PC = some (sitePC base i))
    (effect : (executeScalar (siteAt i).scalar).run (put s .nextPC (straight base i)) =
      .ok (.Retire_Success ()) updated)
    (atNext : updated.regs.get? .nextPC = some target) :
    (retireDecoded (siteAt i).encoding.width (siteAt i).instr).run s = .ok true (put updated .PC target) := by
  have readPC : (get_arch_pc ()).run s = .ok (sitePC base i) s := run_read s .PC _ atPC
  simp only [straight] at effect
  simp only [retireDecoded, prepare, run_bind, readPC, run_next_pc,
    exec_scalar_of_site (site_listed i), effect, run_tick _ _ atNext, run_pure]

theorem Replay.append {place : Placement} {clock : Discv5.ShellNow.LinuxRISCV64.ClockCompletion}
    {random : RandomReply} {base out stop : Address} {s t u : Machine} {xs ys : List Observation}
    (prefixRun : Replay place clock random base out stop s xs t)
    (suffixRun : Replay place clock random base out stop t ys u) :
    Replay place clock random base out stop s (xs ++ ys) u := by
  induction prefixRun with
  | done => exact suffixRun
  | next i ordinary here inside fetched decoded retired _ ih =>
    exact .next i ordinary here inside fetched decoded retired (ih suffixRun)
  | nested here inside fetched decoded retired target resume child _ ih =>
    simpa only [List.cons_append, List.append_assoc] using
      Replay.nested here inside fetched decoded retired target resume child (ih suffixRun)
  | random here inside fetched decoded trapped number pointer count flags _ ih =>
    exact .random here inside fetched decoded trapped number pointer count flags (ih suffixRun)

end Discv5.ShellClock.RISCV64.Linux
