import Proofs.Discv5ResultRecordRISCV64Replay

namespace Discv5.Model.ResultRecord.RISCV64

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM
open Discv5.LoadBE.RISCV64 (Machine Site)

set_option maxRecDepth 20000
set_option maxHeartbeats 3500000

theorem site_even (base : Address) (aligned : base.toNat % 4 = 0) (site : Fin 8) :
    Sail.BitVec.access (sitePC base site) 0 = 0#1 := by
  apply aligned_offset base (by omega)
  exact (site_bounds (site_member site)).2.1

theorem branch_destination (base : Address) (site target : Fin 8) (jump : Address)
    (offsets : BitVec.ofNat 64 (siteAt site).offset + jump =
      BitVec.ofNat 64 (siteAt target).offset) :
    sitePC base site + jump = sitePC base target := by
  simp only [sitePC, BitVec.add_assoc, offsets]

theorem Cursor.conditional {mapping : LinuxMapping} {initial s : Machine} {base : Address}
    {context table : Region} {site yes no : Fin 8}
    (start : Cursor initial base site s) (env : ReplayEnvironment mapping initial base context table)
    (condition : Prop) [Decidable condition]
    (adjacent : (siteAt site).offset + (siteAt site).encoding.width = (siteAt no).offset)
    (effect : (executeScalar (siteAt site).scalar).run (prepared base site s) =
      .ok (.Retire_Success ()) (if condition then put (prepared base site s) .nextPC (sitePC base yes)
        else prepared base site s)) :
    let target := if condition then yes else no
    let after := if condition then branchTo base site s (sitePC base yes) else advanced base site s
    FramedReplay base s [observe base (siteAt site) s] after ∧ Cursor initial base target after := by
  by_cases taken : condition
  · simp only [if_pos taken] at effect ⊢
    exact start.branched env effect
  · simp only [if_neg taken] at effect ⊢
    exact start.forwarded env adjacent effect

theorem write1 {mapping : LinuxMapping} {initial s : Machine} {base : Address}
    {context table : Region} (env : ReplayEnvironment mapping initial base context table)
    (start : Cursor initial base 1 s) (source : Address) (known : s.regs.get? .x10 = some source)
    (allowed : authorizes context table (source + 8#64) 8)
    (aligned : (source + 8#64).toNat % 8 = 0) :
    let t := writeAdvanced base 1 s .x5 (mappedBytes mapping (source + 8#64) 8)
    FramedReplay base s [observationAt base (siteAt 1) (some (source + 8#64, 8))] t ∧ Cursor initial base 2 t := by
  let ready := prepared base 1 s
  have sourceKnown : ready.regs.get? .x10 = some source :=
    (prepared_read base 1 s .x10 (by decide)).trans known
  have memory := read_from_register env (start.frame.trans (prepared_preserves base 1 s))
    (r 10) source 8#64 8 (read_x10 ready source sourceKnown) (.inr rfl) allowed (fun _ => aligned)
  have evaluated := site1 ready _ memory
  have event : observe base (siteAt 1) s = observationAt base (siteAt 1) (some (source + 8#64, 8)) := by
    change observationAt base (siteAt 1) ((s.regs.get? .x10).map (fun p => (p + 8#64, 8))) = _
    rw [known]
    rfl
  have run := start.written env (next := 2) .x5 _ (by decide) (by decide) rfl evaluated
  rw [event] at run
  exact run

theorem write2 {mapping : LinuxMapping} {initial s : Machine} {base : Address}
    {context table : Region} (env : ReplayEnvironment mapping initial base context table)
    (start : Cursor initial base 2 s) (source : Address) (known : s.regs.get? .x5 = some source)
    (allowed : authorizes context table (source + 184#64) 8)
    (aligned : (source + 184#64).toNat % 8 = 0) :
    let t := writeAdvanced base 2 s .x11 (mappedBytes mapping (source + 184#64) 8)
    FramedReplay base s [observationAt base (siteAt 2) (some (source + 184#64, 8))] t ∧ Cursor initial base 3 t := by
  let ready := prepared base 2 s
  have sourceKnown : ready.regs.get? .x5 = some source :=
    (prepared_read base 2 s .x5 (by decide)).trans known
  have memory := read_from_register env (start.frame.trans (prepared_preserves base 2 s))
    (r 5) source 184#64 8 (read_x5 ready source sourceKnown) (.inr rfl) allowed (fun _ => aligned)
  have evaluated := site2 ready _ memory
  have event : observe base (siteAt 2) s = observationAt base (siteAt 2) (some (source + 184#64, 8)) := by
    change observationAt base (siteAt 2) ((s.regs.get? .x5).map (fun p => (p + 184#64, 8))) = _
    rw [known]
    rfl
  have run := start.written env (next := 3) .x11 _ (by decide) (by decide) rfl evaluated
  rw [event] at run
  exact run

theorem write3 {mapping : LinuxMapping} {initial s : Machine} {base : Address}
    {context table : Region} (env : ReplayEnvironment mapping initial base context table)
    (start : Cursor initial base 3 s) (source : Address) (known : s.regs.get? .x5 = some source) :
    let t := writeAdvanced base 3 s .x10 (source + 192#64)
    FramedReplay base s [observationAt base (siteAt 3) (none)] t ∧ Cursor initial base 4 t := by
  let ready := prepared base 3 s
  have sourceKnown : ready.regs.get? .x5 = some source :=
    (prepared_read base 3 s .x5 (by decide)).trans known
  exact start.written env (next := 4) .x10 _ (by decide) (by decide) rfl
    (site3 ready source sourceKnown)

theorem write5 {mapping : LinuxMapping} {initial s : Machine} {base : Address}
    {context table : Region} (env : ReplayEnvironment mapping initial base context table)
    (start : Cursor initial base 5 s) (source : Address) (known : s.regs.get? .x11 = some source) :
    let t := writeAdvanced base 5 s .x10 (source + 144#64)
    FramedReplay base s [observationAt base (siteAt 5) (none)] t ∧ Cursor initial base 6 t := by
  let ready := prepared base 5 s
  have sourceKnown : ready.regs.get? .x11 = some source :=
    (prepared_read base 5 s .x11 (by decide)).trans known
  exact start.written env (next := 6) .x10 _ (by decide) (by decide) rfl
    (site5 ready source sourceKnown)

theorem write6 {mapping : LinuxMapping} {initial s : Machine} {base : Address}
    {context table : Region} (env : ReplayEnvironment mapping initial base context table)
    (start : Cursor initial base 6 s) (source : Address) (known : s.regs.get? .x11 = some source)
    (allowed : authorizes context table (source + 136#64) 8)
    (aligned : (source + 136#64).toNat % 8 = 0) :
    let t := writeAdvanced base 6 s .x11 (mappedBytes mapping (source + 136#64) 8)
    FramedReplay base s [observationAt base (siteAt 6) (some (source + 136#64, 8))] t ∧ Cursor initial base 7 t := by
  let ready := prepared base 6 s
  have sourceKnown : ready.regs.get? .x11 = some source :=
    (prepared_read base 6 s .x11 (by decide)).trans known
  have memory := read_from_register env (start.frame.trans (prepared_preserves base 6 s))
    (r 11) source 136#64 8 (read_x11 ready source sourceKnown) (.inr rfl) allowed (fun _ => aligned)
  have evaluated := site6 ready _ memory
  have event : observe base (siteAt 6) s = observationAt base (siteAt 6) (some (source + 136#64, 8)) := by
    change observationAt base (siteAt 6) ((s.regs.get? .x11).map (fun p => (p + 136#64, 8))) = _
    rw [known]
    rfl
  have run := start.written env (next := 7) .x11 _ (by decide) (by decide) rfl evaluated
  rw [event] at run
  exact run

theorem branch0 {mapping : LinuxMapping} {initial s : Machine} {base : Address}
    {context table : Region} (env : ReplayEnvironment mapping initial base context table)
    (start : Cursor initial base 0 s) (a : Address) (known : s.regs.get? .x11 = some a) :
    let take := a ≠ 0#64
    let t := if take then branchTo base 0 s (sitePC base 5) else advanced base 0 s
    FramedReplay base s [observationAt base (siteAt 0) none] t ∧
      Cursor initial base (if take then 5 else 1) t := by
  let ready := prepared base 0 s
  have leftKnown : ready.regs.get? .x11 = some a :=
    (prepared_read base 0 s .x11 (by decide)).trans known
  have target := branch_destination base 0 5 16#64 (by decide)
  have aligned : Sail.BitVec.access (sitePC base 0 + 16#64) 0 = 0#1 :=
    target.symm ▸ site_even base env.aligned 5
  have evaluated := site0 ready (sitePC base 0) a start.prepared_pc
    leftKnown aligned (start.compressed env)
  have outcome : (executeScalar (siteAt 0).scalar).run ready =
      .ok (.Retire_Success ()) (if a ≠ 0#64 then put ready .nextPC (sitePC base 5) else ready) := by
    rw [← target]
    exact evaluated
  exact start.conditional env (a ≠ 0#64) (yes := 5) (no := 1) rfl outcome

theorem returnAt {mapping : LinuxMapping} {initial s : Machine} {base target : Address}
    {context table : Region} {site : Fin 8}
    (env : ReplayEnvironment mapping initial base context table) (start : Cursor initial base site s)
    (instruction : (siteAt site).scalar = .JALR (0, r 1, r 0))
    (silent : observe base (siteAt site) s = observationAt base (siteAt site) none)
    (linkKnown : initial.regs.get? .x1 = some target)
    (alignment : Sail.BitVec.access target 0 = 0#1) :
    let final := branchTo base site s target
    FramedReplay base s [observationAt base (siteAt site) none] final ∧
      final.regs.get? .PC = some target := by
  let ready := prepared base site s
  have link : ready.regs.get? .x1 = some target :=
    (prepared_read base site s .x1 (by decide)).trans ((start.frame.registers .x1 (by decide)).trans linkKnown)
  obtain ⟨compressed, noPad⟩ := env.platform.profile ready
    (start.frame.trans (prepared_preserves base site s))
  have evaluated : (executeScalar (siteAt site).scalar).run ready =
      .ok (.Retire_Success ()) (put ready .nextPC target) := by
    rw [instruction]
    exact run_return ready target (sequentialTarget base site) link
      (read_put s .nextPC _) alignment compressed noPad
  have out := start.retired env target evaluated
  rw [silent] at out
  exact out

end Discv5.Model.ResultRecord.RISCV64
