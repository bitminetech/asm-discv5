import Proofs.Discv5NodeCountRISCV64Replay

namespace Discv5.Model.NodeCount.RISCV64

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM
open Discv5.LoadBE.RISCV64 (Machine Site)

set_option maxRecDepth 20000
set_option maxHeartbeats 3500000

theorem site_even (base : Address) (aligned : base.toNat % 4 = 0) (site : Fin 28) :
    Sail.BitVec.access (sitePC base site) 0 = 0#1 := by
  apply aligned_offset base (by omega)
  exact (site_bounds (site_member site)).2.1

theorem branch_destination (base : Address) (site target : Fin 28) (jump : Address)
    (offsets : BitVec.ofNat 64 (siteAt site).offset + jump =
      BitVec.ofNat 64 (siteAt target).offset) :
    sitePC base site + jump = sitePC base target := by
  simp only [sitePC, BitVec.add_assoc, offsets]

theorem Cursor.conditional {mapping : LinuxMapping} {initial s : Machine} {base : Address}
    {context table : Region} {site yes no : Fin 28}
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

theorem write0 {mapping : LinuxMapping} {initial s : Machine} {base : Address}
    {context table : Region} (env : ReplayEnvironment mapping initial base context table)
    (start : Cursor initial base 0 s) (source : Address) (known : s.regs.get? .x10 = some source)
    (allowed : authorizes context table (source + 8#64) 8)
    (aligned : (source + 8#64).toNat % 8 = 0) :
    let t := writeAdvanced base 0 s .x5 (mappedBytes mapping (source + 8#64) 8)
    FramedReplay base s [observationAt base (siteAt 0) (some (source + 8#64, 8))] t ∧ Cursor initial base 1 t := by
  let ready := prepared base 0 s
  have sourceKnown : ready.regs.get? .x10 = some source :=
    (prepared_read base 0 s .x10 (by decide)).trans known
  have memory := read_from_register env (start.frame.trans (prepared_preserves base 0 s))
    (r 10) source 8#64 8 (read_x10 ready source sourceKnown) (.inr rfl) allowed (fun _ => aligned)
  have evaluated := site0 ready _ memory
  have event : observe base (siteAt 0) s = observationAt base (siteAt 0) (some (source + 8#64, 8)) := by
    change observationAt base (siteAt 0) ((s.regs.get? .x10).map (fun p => (p + 8#64, 8))) = _
    rw [known]
    rfl
  have run := start.written env (next := 1) .x5 _ (by decide) (by decide) rfl evaluated
  rw [event] at run
  exact run

theorem write1 {mapping : LinuxMapping} {initial s : Machine} {base : Address}
    {context table : Region} (env : ReplayEnvironment mapping initial base context table)
    (start : Cursor initial base 1 s) :
    let t := writeAdvanced base 1 s .x17 (4096#64)
    FramedReplay base s [observationAt base (siteAt 1) (none)] t ∧ Cursor initial base 2 t := by
  let ready := prepared base 1 s
  have evaluated := site1 ready
  have run := start.written env (next := 2) .x17 _ (by decide) (by decide) rfl evaluated
  exact run

theorem write2 {mapping : LinuxMapping} {initial s : Machine} {base : Address}
    {context table : Region} (env : ReplayEnvironment mapping initial base context table)
    (start : Cursor initial base 2 s) (source : Address) (known : s.regs.get? .x17 = some source) :
    let t := writeAdvanced base 2 s .x17 (source + (-2000#64))
    FramedReplay base s [observationAt base (siteAt 2) (none)] t ∧ Cursor initial base 3 t := by
  let ready := prepared base 2 s
  have sourceKnown : ready.regs.get? .x17 = some source :=
    (prepared_read base 2 s .x17 (by decide)).trans known
  have evaluated := site2 ready source sourceKnown
  have run := start.written env (next := 3) .x17 _ (by decide) (by decide) rfl evaluated
  exact run

theorem write3 {mapping : LinuxMapping} {initial s : Machine} {base : Address}
    {context table : Region} (env : ReplayEnvironment mapping initial base context table)
    (start : Cursor initial base 3 s) (source : Address) (known : s.regs.get? .x5 = some source) (offset : Address) (modifier : s.regs.get? .x17 = some offset) :
    let t := writeAdvanced base 3 s .x6 (source + offset)
    FramedReplay base s [observationAt base (siteAt 3) (none)] t ∧ Cursor initial base 4 t := by
  let ready := prepared base 3 s
  have sourceKnown : ready.regs.get? .x5 = some source :=
    (prepared_read base 3 s .x5 (by decide)).trans known
  have offsetKnown : ready.regs.get? .x17 = some offset :=
    (prepared_read base 3 s .x17 (by decide)).trans modifier
  have evaluated := site3 ready source offset sourceKnown offsetKnown
  have run := start.written env (next := 4) .x6 _ (by decide) (by decide) rfl evaluated
  exact run

theorem write4 {mapping : LinuxMapping} {initial s : Machine} {base : Address}
    {context table : Region} (env : ReplayEnvironment mapping initial base context table)
    (start : Cursor initial base 4 s) :
    let t := writeAdvanced base 4 s .x7 (442#64)
    FramedReplay base s [observationAt base (siteAt 4) (none)] t ∧ Cursor initial base 5 t := by
  let ready := prepared base 4 s
  have evaluated := site4 ready
  have run := start.written env (next := 5) .x7 _ (by decide) (by decide) rfl evaluated
  exact run

theorem write5 {mapping : LinuxMapping} {initial s : Machine} {base : Address}
    {context table : Region} (env : ReplayEnvironment mapping initial base context table)
    (start : Cursor initial base 5 s) :
    let t := writeAdvanced base 5 s .x10 (0#64)
    FramedReplay base s [observationAt base (siteAt 5) (none)] t ∧ Cursor initial base 6 t := by
  let ready := prepared base 5 s
  have evaluated := site5 ready
  have run := start.written env (next := 6) .x10 _ (by decide) (by decide) rfl evaluated
  exact run

theorem write6 {mapping : LinuxMapping} {initial s : Machine} {base : Address}
    {context table : Region} (env : ReplayEnvironment mapping initial base context table)
    (start : Cursor initial base 6 s) :
    let t := writeAdvanced base 6 s .x28 (0#64)
    FramedReplay base s [observationAt base (siteAt 6) (none)] t ∧ Cursor initial base 7 t := by
  let ready := prepared base 6 s
  have evaluated := site6 ready
  have run := start.written env (next := 7) .x28 _ (by decide) (by decide) rfl evaluated
  exact run

theorem write7 {mapping : LinuxMapping} {initial s : Machine} {base : Address}
    {context table : Region} (env : ReplayEnvironment mapping initial base context table)
    (start : Cursor initial base 7 s) :
    let t := writeAdvanced base 7 s .x29 (0#64)
    FramedReplay base s [observationAt base (siteAt 7) (none)] t ∧ Cursor initial base 8 t := by
  let ready := prepared base 7 s
  have evaluated := site7 ready
  have run := start.written env (next := 8) .x29 _ (by decide) (by decide) rfl evaluated
  exact run

theorem write8 {mapping : LinuxMapping} {initial s : Machine} {base : Address}
    {context table : Region} (env : ReplayEnvironment mapping initial base context table)
    (start : Cursor initial base 8 s) (source : Address) (known : s.regs.get? .x6 = some source)
    (allowed : authorizes context table (source + 104#64) 1) :
    let t := writeAdvanced base 8 s .x5 ((mapping.byteAt (source + 104#64)).zeroExtend 64)
    FramedReplay base s [observationAt base (siteAt 8) (some (source + 104#64, 1))] t ∧ Cursor initial base 9 t := by
  let ready := prepared base 8 s
  have sourceKnown : ready.regs.get? .x6 = some source :=
    (prepared_read base 8 s .x6 (by decide)).trans known
  have memory := read_from_register env (start.frame.trans (prepared_preserves base 8 s))
    (r 6) source 104#64 1 (read_x6 ready source sourceKnown) (.inl rfl) allowed (by intro h; contradiction)
  have evaluated := site8 ready _ memory
  have event : observe base (siteAt 8) s = observationAt base (siteAt 8) (some (source + 104#64, 1)) := by
    change observationAt base (siteAt 8) ((s.regs.get? .x6).map (fun p => (p + 104#64, 1))) = _
    rw [known]
    rfl
  have run := start.written env (next := 9) .x5 _ (by decide) (by decide) rfl evaluated
  rw [event] at run
  exact run

theorem write11 {mapping : LinuxMapping} {initial s : Machine} {base : Address}
    {context table : Region} (env : ReplayEnvironment mapping initial base context table)
    (start : Cursor initial base 11 s) (source : Address) (known : s.regs.get? .x6 = some source) :
    let t := writeAdvanced base 11 s .x28 (source)
    FramedReplay base s [observationAt base (siteAt 11) (none)] t ∧ Cursor initial base 12 t := by
  let ready := prepared base 11 s
  have sourceKnown : ready.regs.get? .x6 = some source :=
    (prepared_read base 11 s .x6 (by decide)).trans known
  have evaluated := site11 ready source sourceKnown
  have run := start.written env (next := 12) .x28 _ (by decide) (by decide) rfl evaluated
  exact run

theorem write14 {mapping : LinuxMapping} {initial s : Machine} {base : Address}
    {context table : Region} (env : ReplayEnvironment mapping initial base context table)
    (start : Cursor initial base 14 s) (source : Address) (known : s.regs.get? .x6 = some source)
    (allowed : authorizes context table (source + 105#64) 1) :
    let t := writeAdvanced base 14 s .x5 ((mapping.byteAt (source + 105#64)).zeroExtend 64)
    FramedReplay base s [observationAt base (siteAt 14) (some (source + 105#64, 1))] t ∧ Cursor initial base 15 t := by
  let ready := prepared base 14 s
  have sourceKnown : ready.regs.get? .x6 = some source :=
    (prepared_read base 14 s .x6 (by decide)).trans known
  have memory := read_from_register env (start.frame.trans (prepared_preserves base 14 s))
    (r 6) source 105#64 1 (read_x6 ready source sourceKnown) (.inl rfl) allowed (by intro h; contradiction)
  have evaluated := site14 ready _ memory
  have event : observe base (siteAt 14) s = observationAt base (siteAt 14) (some (source + 105#64, 1)) := by
    change observationAt base (siteAt 14) ((s.regs.get? .x6).map (fun p => (p + 105#64, 1))) = _
    rw [known]
    rfl
  have run := start.written env (next := 15) .x5 _ (by decide) (by decide) rfl evaluated
  rw [event] at run
  exact run

theorem write16 {mapping : LinuxMapping} {initial s : Machine} {base : Address}
    {context table : Region} (env : ReplayEnvironment mapping initial base context table)
    (start : Cursor initial base 16 s) (source : Address) (known : s.regs.get? .x10 = some source) :
    let t := writeAdvanced base 16 s .x10 (source + 1#64)
    FramedReplay base s [observationAt base (siteAt 16) (none)] t ∧ Cursor initial base 17 t := by
  let ready := prepared base 16 s
  have sourceKnown : ready.regs.get? .x10 = some source :=
    (prepared_read base 16 s .x10 (by decide)).trans known
  have evaluated := site16 ready source sourceKnown
  have run := start.written env (next := 17) .x10 _ (by decide) (by decide) rfl evaluated
  exact run

theorem write18 {mapping : LinuxMapping} {initial s : Machine} {base : Address}
    {context table : Region} (env : ReplayEnvironment mapping initial base context table)
    (start : Cursor initial base 18 s) (source : Address) (known : s.regs.get? .x6 = some source)
    (allowed : authorizes context table (source + 120#64) 8)
    (aligned : (source + 120#64).toNat % 8 = 0) :
    let t := writeAdvanced base 18 s .x5 (mappedBytes mapping (source + 120#64) 8)
    FramedReplay base s [observationAt base (siteAt 18) (some (source + 120#64, 8))] t ∧ Cursor initial base 19 t := by
  let ready := prepared base 18 s
  have sourceKnown : ready.regs.get? .x6 = some source :=
    (prepared_read base 18 s .x6 (by decide)).trans known
  have memory := read_from_register env (start.frame.trans (prepared_preserves base 18 s))
    (r 6) source 120#64 8 (read_x6 ready source sourceKnown) (.inr rfl) allowed (fun _ => aligned)
  have evaluated := site18 ready _ memory
  have event : observe base (siteAt 18) s = observationAt base (siteAt 18) (some (source + 120#64, 8)) := by
    change observationAt base (siteAt 18) ((s.regs.get? .x6).map (fun p => (p + 120#64, 8))) = _
    rw [known]
    rfl
  have run := start.written env (next := 19) .x5 _ (by decide) (by decide) rfl evaluated
  rw [event] at run
  exact run

theorem write19 {mapping : LinuxMapping} {initial s : Machine} {base : Address}
    {context table : Region} (env : ReplayEnvironment mapping initial base context table)
    (start : Cursor initial base 19 s) (source : Address) (known : s.regs.get? .x29 = some source)
    (allowed : authorizes context table (source + 120#64) 8)
    (aligned : (source + 120#64).toNat % 8 = 0) :
    let t := writeAdvanced base 19 s .x30 (mappedBytes mapping (source + 120#64) 8)
    FramedReplay base s [observationAt base (siteAt 19) (some (source + 120#64, 8))] t ∧ Cursor initial base 20 t := by
  let ready := prepared base 19 s
  have sourceKnown : ready.regs.get? .x29 = some source :=
    (prepared_read base 19 s .x29 (by decide)).trans known
  have memory := read_from_register env (start.frame.trans (prepared_preserves base 19 s))
    (r 29) source 120#64 8 (read_x29 ready source sourceKnown) (.inr rfl) allowed (fun _ => aligned)
  have evaluated := site19 ready _ memory
  have event : observe base (siteAt 19) s = observationAt base (siteAt 19) (some (source + 120#64, 8)) := by
    change observationAt base (siteAt 19) ((s.regs.get? .x29).map (fun p => (p + 120#64, 8))) = _
    rw [known]
    rfl
  have run := start.written env (next := 20) .x30 _ (by decide) (by decide) rfl evaluated
  rw [event] at run
  exact run

theorem write21 {mapping : LinuxMapping} {initial s : Machine} {base : Address}
    {context table : Region} (env : ReplayEnvironment mapping initial base context table)
    (start : Cursor initial base 21 s) (source : Address) (known : s.regs.get? .x6 = some source) :
    let t := writeAdvanced base 21 s .x29 (source)
    FramedReplay base s [observationAt base (siteAt 21) (none)] t ∧ Cursor initial base 22 t := by
  let ready := prepared base 21 s
  have sourceKnown : ready.regs.get? .x6 = some source :=
    (prepared_read base 21 s .x6 (by decide)).trans known
  have evaluated := site21 ready source sourceKnown
  have run := start.written env (next := 22) .x29 _ (by decide) (by decide) rfl evaluated
  exact run

theorem write22 {mapping : LinuxMapping} {initial s : Machine} {base : Address}
    {context table : Region} (env : ReplayEnvironment mapping initial base context table)
    (start : Cursor initial base 22 s) (source : Address) (known : s.regs.get? .x6 = some source) :
    let t := writeAdvanced base 22 s .x6 (source + 448#64)
    FramedReplay base s [observationAt base (siteAt 22) (none)] t ∧ Cursor initial base 23 t := by
  let ready := prepared base 22 s
  have sourceKnown : ready.regs.get? .x6 = some source :=
    (prepared_read base 22 s .x6 (by decide)).trans known
  have evaluated := site22 ready source sourceKnown
  have run := start.written env (next := 23) .x6 _ (by decide) (by decide) rfl evaluated
  exact run

theorem write23 {mapping : LinuxMapping} {initial s : Machine} {base : Address}
    {context table : Region} (env : ReplayEnvironment mapping initial base context table)
    (start : Cursor initial base 23 s) (source : Address) (known : s.regs.get? .x7 = some source) :
    let t := writeAdvanced base 23 s .x7 (source + (-1#64))
    FramedReplay base s [observationAt base (siteAt 23) (none)] t ∧ Cursor initial base 24 t := by
  let ready := prepared base 23 s
  have sourceKnown : ready.regs.get? .x7 = some source :=
    (prepared_read base 23 s .x7 (by decide)).trans known
  have evaluated := site23 ready source sourceKnown
  have run := start.written env (next := 24) .x7 _ (by decide) (by decide) rfl evaluated
  exact run

theorem write25 {mapping : LinuxMapping} {initial s : Machine} {base : Address}
    {context table : Region} (env : ReplayEnvironment mapping initial base context table)
    (start : Cursor initial base 25 s) (source : Address) (known : s.regs.get? .x28 = some source) :
    let t := writeAdvanced base 25 s .x11 (source)
    FramedReplay base s [observationAt base (siteAt 25) (none)] t ∧ Cursor initial base 26 t := by
  let ready := prepared base 25 s
  have sourceKnown : ready.regs.get? .x28 = some source :=
    (prepared_read base 25 s .x28 (by decide)).trans known
  have evaluated := site25 ready source sourceKnown
  have run := start.written env (next := 26) .x11 _ (by decide) (by decide) rfl evaluated
  exact run

theorem write26 {mapping : LinuxMapping} {initial s : Machine} {base : Address}
    {context table : Region} (env : ReplayEnvironment mapping initial base context table)
    (start : Cursor initial base 26 s) (source : Address) (known : s.regs.get? .x29 = some source) :
    let t := writeAdvanced base 26 s .x12 (source)
    FramedReplay base s [observationAt base (siteAt 26) (none)] t ∧ Cursor initial base 27 t := by
  let ready := prepared base 26 s
  have sourceKnown : ready.regs.get? .x29 = some source :=
    (prepared_read base 26 s .x29 (by decide)).trans known
  have evaluated := site26 ready source sourceKnown
  have run := start.written env (next := 27) .x12 _ (by decide) (by decide) rfl evaluated
  exact run

theorem branch9 {mapping : LinuxMapping} {initial s : Machine} {base : Address}
    {context table : Region} (env : ReplayEnvironment mapping initial base context table)
    (start : Cursor initial base 9 s) (a : Address) (known : s.regs.get? .x5 = some a) :
    let take := a ≠ 0#64
    let t := if take then branchTo base 9 s (sitePC base 13) else advanced base 9 s
    FramedReplay base s [observationAt base (siteAt 9) none] t ∧
      Cursor initial base (if take then 13 else 10) t := by
  let ready := prepared base 9 s
  have leftKnown : ready.regs.get? .x5 = some a :=
    (prepared_read base 9 s .x5 (by decide)).trans known
  have target := branch_destination base 9 13 12#64 (by decide)
  have aligned : Sail.BitVec.access (sitePC base 9 + 12#64) 0 = 0#1 :=
    target.symm ▸ site_even base env.aligned 13
  have evaluated := site9 ready (sitePC base 9) a start.prepared_pc
    leftKnown aligned (start.compressed env)
  have outcome : (executeScalar (siteAt 9).scalar).run ready =
      .ok (.Retire_Success ()) (if a ≠ 0#64 then put ready .nextPC (sitePC base 13) else ready) := by
    rw [← target]
    exact evaluated
  exact start.conditional env (a ≠ 0#64) (yes := 13) (no := 10) rfl outcome

theorem branch10 {mapping : LinuxMapping} {initial s : Machine} {base : Address}
    {context table : Region} (env : ReplayEnvironment mapping initial base context table)
    (start : Cursor initial base 10 s) (a : Address) (known : s.regs.get? .x28 = some a) :
    let take := a ≠ 0#64
    let t := if take then branchTo base 10 s (sitePC base 22) else advanced base 10 s
    FramedReplay base s [observationAt base (siteAt 10) none] t ∧
      Cursor initial base (if take then 22 else 11) t := by
  let ready := prepared base 10 s
  have leftKnown : ready.regs.get? .x28 = some a :=
    (prepared_read base 10 s .x28 (by decide)).trans known
  have target := branch_destination base 10 22 40#64 (by decide)
  have aligned : Sail.BitVec.access (sitePC base 10 + 40#64) 0 = 0#1 :=
    target.symm ▸ site_even base env.aligned 22
  have evaluated := site10 ready (sitePC base 10) a start.prepared_pc
    leftKnown aligned (start.compressed env)
  have outcome : (executeScalar (siteAt 10).scalar).run ready =
      .ok (.Retire_Success ()) (if a ≠ 0#64 then put ready .nextPC (sitePC base 22) else ready) := by
    rw [← target]
    exact evaluated
  exact start.conditional env (a ≠ 0#64) (yes := 22) (no := 11) rfl outcome

theorem branch13 {mapping : LinuxMapping} {initial s : Machine} {base : Address}
    {context table : Region} (env : ReplayEnvironment mapping initial base context table)
    (start : Cursor initial base 13 s) (a : Address) (known : s.regs.get? .x5 = some a) (b : Address) (other : s.regs.get? .x12 = some b) :
    let take := a ≠ b
    let t := if take then branchTo base 13 s (sitePC base 22) else advanced base 13 s
    FramedReplay base s [observationAt base (siteAt 13) none] t ∧
      Cursor initial base (if take then 22 else 14) t := by
  let ready := prepared base 13 s
  have leftKnown : ready.regs.get? .x5 = some a :=
    (prepared_read base 13 s .x5 (by decide)).trans known
  have target := branch_destination base 13 22 32#64 (by decide)
  have aligned : Sail.BitVec.access (sitePC base 13 + 32#64) 0 = 0#1 :=
    target.symm ▸ site_even base env.aligned 22
  have rightKnown : ready.regs.get? .x12 = some b :=
    (prepared_read base 13 s .x12 (by decide)).trans other
  have evaluated := site13 ready (sitePC base 13) a b rightKnown start.prepared_pc
    leftKnown aligned (start.compressed env)
  have outcome : (executeScalar (siteAt 13).scalar).run ready =
      .ok (.Retire_Success ()) (if a ≠ b then put ready .nextPC (sitePC base 22) else ready) := by
    rw [← target]
    exact evaluated
  exact start.conditional env (a ≠ b) (yes := 22) (no := 14) rfl outcome

theorem branch15 {mapping : LinuxMapping} {initial s : Machine} {base : Address}
    {context table : Region} (env : ReplayEnvironment mapping initial base context table)
    (start : Cursor initial base 15 s) (a : Address) (known : s.regs.get? .x5 = some a) (b : Address) (other : s.regs.get? .x11 = some b) :
    let take := a ≠ b
    let t := if take then branchTo base 15 s (sitePC base 22) else advanced base 15 s
    FramedReplay base s [observationAt base (siteAt 15) none] t ∧
      Cursor initial base (if take then 22 else 16) t := by
  let ready := prepared base 15 s
  have leftKnown : ready.regs.get? .x5 = some a :=
    (prepared_read base 15 s .x5 (by decide)).trans known
  have target := branch_destination base 15 22 24#64 (by decide)
  have aligned : Sail.BitVec.access (sitePC base 15 + 24#64) 0 = 0#1 :=
    target.symm ▸ site_even base env.aligned 22
  have rightKnown : ready.regs.get? .x11 = some b :=
    (prepared_read base 15 s .x11 (by decide)).trans other
  have evaluated := site15 ready (sitePC base 15) a b rightKnown start.prepared_pc
    leftKnown aligned (start.compressed env)
  have outcome : (executeScalar (siteAt 15).scalar).run ready =
      .ok (.Retire_Success ()) (if a ≠ b then put ready .nextPC (sitePC base 22) else ready) := by
    rw [← target]
    exact evaluated
  exact start.conditional env (a ≠ b) (yes := 22) (no := 16) rfl outcome

theorem branch17 {mapping : LinuxMapping} {initial s : Machine} {base : Address}
    {context table : Region} (env : ReplayEnvironment mapping initial base context table)
    (start : Cursor initial base 17 s) (a : Address) (known : s.regs.get? .x29 = some a) :
    let take := a = 0#64
    let t := if take then branchTo base 17 s (sitePC base 21) else advanced base 17 s
    FramedReplay base s [observationAt base (siteAt 17) none] t ∧
      Cursor initial base (if take then 21 else 18) t := by
  let ready := prepared base 17 s
  have leftKnown : ready.regs.get? .x29 = some a :=
    (prepared_read base 17 s .x29 (by decide)).trans known
  have target := branch_destination base 17 21 16#64 (by decide)
  have aligned : Sail.BitVec.access (sitePC base 17 + 16#64) 0 = 0#1 :=
    target.symm ▸ site_even base env.aligned 21
  have evaluated := site17 ready (sitePC base 17) a start.prepared_pc
    leftKnown aligned (start.compressed env)
  have outcome : (executeScalar (siteAt 17).scalar).run ready =
      .ok (.Retire_Success ()) (if a = 0#64 then put ready .nextPC (sitePC base 21) else ready) := by
    rw [← target]
    exact evaluated
  exact start.conditional env (a = 0#64) (yes := 21) (no := 18) rfl outcome

theorem branch20 {mapping : LinuxMapping} {initial s : Machine} {base : Address}
    {context table : Region} (env : ReplayEnvironment mapping initial base context table)
    (start : Cursor initial base 20 s) (a : Address) (known : s.regs.get? .x5 = some a) (b : Address) (other : s.regs.get? .x30 = some b) :
    let take := b.toNat ≤ a.toNat
    let t := if take then branchTo base 20 s (sitePC base 22) else advanced base 20 s
    FramedReplay base s [observationAt base (siteAt 20) none] t ∧
      Cursor initial base (if take then 22 else 21) t := by
  let ready := prepared base 20 s
  have leftKnown : ready.regs.get? .x5 = some a :=
    (prepared_read base 20 s .x5 (by decide)).trans known
  have target := branch_destination base 20 22 6#64 (by decide)
  have aligned : Sail.BitVec.access (sitePC base 20 + 6#64) 0 = 0#1 :=
    target.symm ▸ site_even base env.aligned 22
  have rightKnown : ready.regs.get? .x30 = some b :=
    (prepared_read base 20 s .x30 (by decide)).trans other
  have evaluated := site20 ready (sitePC base 20) a b rightKnown start.prepared_pc
    leftKnown aligned (start.compressed env)
  have outcome : (executeScalar (siteAt 20).scalar).run ready =
      .ok (.Retire_Success ()) (if b.toNat ≤ a.toNat then put ready .nextPC (sitePC base 22) else ready) := by
    rw [← target]
    exact evaluated
  exact start.conditional env (b.toNat ≤ a.toNat) (yes := 22) (no := 21) rfl outcome

theorem branch24 {mapping : LinuxMapping} {initial s : Machine} {base : Address}
    {context table : Region} (env : ReplayEnvironment mapping initial base context table)
    (start : Cursor initial base 24 s) (a : Address) (known : s.regs.get? .x7 = some a) :
    let take := a ≠ 0#64
    let t := if take then branchTo base 24 s (sitePC base 8) else advanced base 24 s
    FramedReplay base s [observationAt base (siteAt 24) none] t ∧
      Cursor initial base (if take then 8 else 25) t := by
  let ready := prepared base 24 s
  have leftKnown : ready.regs.get? .x7 = some a :=
    (prepared_read base 24 s .x7 (by decide)).trans known
  have target := branch_destination base 24 8 (-54#64) (by decide)
  have aligned : Sail.BitVec.access (sitePC base 24 + (-54#64)) 0 = 0#1 :=
    target.symm ▸ site_even base env.aligned 8
  have evaluated := site24 ready (sitePC base 24) a start.prepared_pc
    leftKnown aligned (start.compressed env)
  have outcome : (executeScalar (siteAt 24).scalar).run ready =
      .ok (.Retire_Success ()) (if a ≠ 0#64 then put ready .nextPC (sitePC base 8) else ready) := by
    rw [← target]
    exact evaluated
  exact start.conditional env (a ≠ 0#64) (yes := 8) (no := 25) rfl outcome

theorem jump12 {mapping : LinuxMapping} {initial s : Machine} {base : Address}
    {context table : Region} (env : ReplayEnvironment mapping initial base context table)
    (start : Cursor initial base 12 s) :
    let t := branchTo base 12 s (sitePC base 22)
    FramedReplay base s [observationAt base (siteAt 12) none] t ∧ Cursor initial base 22 t := by
  let ready := prepared base 12 s
  have target := branch_destination base 12 22 34#64 (by decide)
  have aligned : Sail.BitVec.access (sitePC base 12 + 34#64) 0 = 0#1 :=
    target.symm ▸ site_even base env.aligned 22
  have evaluated := site12 ready (sitePC base 12) (sequentialTarget base 12) start.prepared_pc
    (read_put s .nextPC _) aligned (start.compressed env)
  have execution : (executeScalar (siteAt 12).scalar).run ready =
      .ok (.Retire_Success ()) (put ready .nextPC (sitePC base 22)) := by
    rw [← target]
    exact evaluated
  exact start.branched env execution

end Discv5.Model.NodeCount.RISCV64
