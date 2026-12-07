import Proofs.Discv5NodeRemoveRISCV64Store

namespace Discv5.Model.NodeRemove.RISCV64

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM
open Discv5.LoadBE.RISCV64 (Machine Site)

set_option maxRecDepth 20000
set_option maxHeartbeats 3500000

theorem site_even (base : Address) (aligned : base.toNat % 4 = 0) (site : Fin 32) :
    Sail.BitVec.access (sitePC base site) 0 = 0#1 := by
  apply aligned_offset base (by omega)
  exact (site_bounds (site_member site)).2.1

theorem branch_destination (base : Address) (site target : Fin 32) (jump : Address)
    (offsets : BitVec.ofNat 64 (siteAt site).offset + jump =
      BitVec.ofNat 64 (siteAt target).offset) :
    sitePC base site + jump = sitePC base target := by
  simp only [sitePC, BitVec.add_assoc, offsets]

theorem Cursor.conditional {place : Placement} {initial s : Machine} {base : Address}
    {context table : Region} {site yes no : Fin 32}
    (start : Cursor place table initial base site s) (env : ReplayEnvironment place initial base context table)
    (condition : Prop) [Decidable condition]
    (adjacent : (siteAt site).offset + (siteAt site).encoding.width = (siteAt no).offset)
    (effect : (executeScalar (siteAt site).scalar).run (prepared base site s) =
      .ok (.Retire_Success ()) (if condition then put (prepared base site s) .nextPC (sitePC base yes)
        else prepared base site s)) :
    let target := if condition then yes else no
    let after := if condition then branchTo base site s (sitePC base yes) else advanced base site s
    FramedReplay place table base s [observe base (siteAt site) s] after ∧ Cursor place table initial base target after := by
  by_cases taken : condition
  · simp only [if_pos taken] at effect ⊢
    exact start.branched env effect
  · simp only [if_neg taken] at effect ⊢
    exact start.forwarded env adjacent effect

theorem write0 {place : Placement} {initial s : Machine} {base : Address}
    {context table : Region} (env : ReplayEnvironment place initial base context table)
    (start : Cursor place table initial base 0 s) (source : Address) (known : s.regs.get? .x11 = some source)
    (allowed : authorizes context table (source + 104#64) 1) :
    let t := writeAdvanced base 0 s .x5 (((place.mapping s).byteAt (source + 104#64)).zeroExtend 64)
    FramedReplay place table base s [observationAt base (siteAt 0) (some (.read (source + 104#64) 1))] t ∧
      Cursor place table initial base 1 t := by
  let ready := prepared base 0 s
  have sourceKnown : ready.regs.get? .x11 = some source :=
    (prepared_read base 0 s .x11 (by decide)).trans known
  have memory := read_from_register env (stable_after_prepared (base := base) (site := 0) start.frame)
    (r 11) source 104#64 1 (read_x11 ready source sourceKnown) (.inl rfl) allowed (by intro h; contradiction)
  have evaluated := site0 ready _ memory
  have event : observe base (siteAt 0) s = observationAt base (siteAt 0) (some (.read (source + 104#64) 1)) := by
    change observationAt base (siteAt 0) ((s.regs.get? .x11).map (fun p => .read (p + 104#64) 1)) = _
    rw [known]
    rfl
  have run := start.written env (next := 1) .x5 _ (by decide) (by decide) rfl evaluated
  rw [event] at run
  exact run

theorem write1 {place : Placement} {initial s : Machine} {base : Address}
    {context table : Region} (env : ReplayEnvironment place initial base context table)
    (start : Cursor place table initial base 1 s) (source : Address) (known : s.regs.get? .x11 = some source)
    (allowed : authorizes context table (source + 105#64) 1) :
    let t := writeAdvanced base 1 s .x6 (((place.mapping s).byteAt (source + 105#64)).zeroExtend 64)
    FramedReplay place table base s [observationAt base (siteAt 1) (some (.read (source + 105#64) 1))] t ∧
      Cursor place table initial base 2 t := by
  let ready := prepared base 1 s
  have sourceKnown : ready.regs.get? .x11 = some source :=
    (prepared_read base 1 s .x11 (by decide)).trans known
  have memory := read_from_register env (stable_after_prepared (base := base) (site := 1) start.frame)
    (r 11) source 105#64 1 (read_x11 ready source sourceKnown) (.inl rfl) allowed (by intro h; contradiction)
  have evaluated := site1 ready _ memory
  have event : observe base (siteAt 1) s = observationAt base (siteAt 1) (some (.read (source + 105#64) 1)) := by
    change observationAt base (siteAt 1) ((s.regs.get? .x11).map (fun p => .read (p + 105#64) 1)) = _
    rw [known]
    rfl
  have run := start.written env (next := 2) .x6 _ (by decide) (by decide) rfl evaluated
  rw [event] at run
  exact run

theorem write5 {place : Placement} {initial s : Machine} {base : Address}
    {context table : Region} (env : ReplayEnvironment place initial base context table)
    (start : Cursor place table initial base 5 s) (source : Address) (known : s.regs.get? .x10 = some source)
    (allowed : authorizes context table (source + 8#64) 8)
    (aligned : (source + 8#64).toNat % 8 = 0) :
    let t := writeAdvanced base 5 s .x7 (mappedBytes (place.mapping s) (source + 8#64) 8)
    FramedReplay place table base s [observationAt base (siteAt 5) (some (.read (source + 8#64) 8))] t ∧
      Cursor place table initial base 6 t := by
  let ready := prepared base 5 s
  have sourceKnown : ready.regs.get? .x10 = some source :=
    (prepared_read base 5 s .x10 (by decide)).trans known
  have memory := read_from_register env (stable_after_prepared (base := base) (site := 5) start.frame)
    (r 10) source 8#64 8 (read_x10 ready source sourceKnown) (.inr rfl) allowed (fun _ => aligned)
  have evaluated := site5 ready _ memory
  have event : observe base (siteAt 5) s = observationAt base (siteAt 5) (some (.read (source + 8#64) 8)) := by
    change observationAt base (siteAt 5) ((s.regs.get? .x10).map (fun p => .read (p + 8#64) 8)) = _
    rw [known]
    rfl
  have run := start.written env (next := 6) .x7 _ (by decide) (by decide) rfl evaluated
  rw [event] at run
  exact run

theorem write11 {place : Placement} {initial s : Machine} {base : Address}
    {context table : Region} (env : ReplayEnvironment place initial base context table)
    (start : Cursor place table initial base 11 s) (source : Address) (known : s.regs.get? .x7 = some source)
    (allowed : authorizes context table (source + 104#64) 1) :
    let t := writeAdvanced base 11 s .x30 (((place.mapping s).byteAt (source + 104#64)).zeroExtend 64)
    FramedReplay place table base s [observationAt base (siteAt 11) (some (.read (source + 104#64) 1))] t ∧
      Cursor place table initial base 12 t := by
  let ready := prepared base 11 s
  have sourceKnown : ready.regs.get? .x7 = some source :=
    (prepared_read base 11 s .x7 (by decide)).trans known
  have memory := read_from_register env (stable_after_prepared (base := base) (site := 11) start.frame)
    (r 7) source 104#64 1 (read_x7 ready source sourceKnown) (.inl rfl) allowed (by intro h; contradiction)
  have evaluated := site11 ready _ memory
  have event : observe base (siteAt 11) s = observationAt base (siteAt 11) (some (.read (source + 104#64) 1)) := by
    change observationAt base (siteAt 11) ((s.regs.get? .x7).map (fun p => .read (p + 104#64) 1)) = _
    rw [known]
    rfl
  have run := start.written env (next := 12) .x30 _ (by decide) (by decide) rfl evaluated
  rw [event] at run
  exact run

theorem write14 {place : Placement} {initial s : Machine} {base : Address}
    {context table : Region} (env : ReplayEnvironment place initial base context table)
    (start : Cursor place table initial base 14 s) (source : Address) (known : s.regs.get? .x7 = some source)
    (allowed : authorizes context table (source + 105#64) 1) :
    let t := writeAdvanced base 14 s .x30 (((place.mapping s).byteAt (source + 105#64)).zeroExtend 64)
    FramedReplay place table base s [observationAt base (siteAt 14) (some (.read (source + 105#64) 1))] t ∧
      Cursor place table initial base 15 t := by
  let ready := prepared base 14 s
  have sourceKnown : ready.regs.get? .x7 = some source :=
    (prepared_read base 14 s .x7 (by decide)).trans known
  have memory := read_from_register env (stable_after_prepared (base := base) (site := 14) start.frame)
    (r 7) source 105#64 1 (read_x7 ready source sourceKnown) (.inl rfl) allowed (by intro h; contradiction)
  have evaluated := site14 ready _ memory
  have event : observe base (siteAt 14) s = observationAt base (siteAt 14) (some (.read (source + 105#64) 1)) := by
    change observationAt base (siteAt 14) ((s.regs.get? .x7).map (fun p => .read (p + 105#64) 1)) = _
    rw [known]
    rfl
  have run := start.written env (next := 15) .x30 _ (by decide) (by decide) rfl evaluated
  rw [event] at run
  exact run

theorem write17 {place : Placement} {initial s : Machine} {base : Address}
    {context table : Region} (env : ReplayEnvironment place initial base context table)
    (start : Cursor place table initial base 17 s) (source : Address) (known : s.regs.get? .x7 = some source)
    (allowed : authorizes context table (source + 120#64) 8)
    (aligned : (source + 120#64).toNat % 8 = 0) :
    let t := writeAdvanced base 17 s .x30 (mappedBytes (place.mapping s) (source + 120#64) 8)
    FramedReplay place table base s [observationAt base (siteAt 17) (some (.read (source + 120#64) 8))] t ∧
      Cursor place table initial base 18 t := by
  let ready := prepared base 17 s
  have sourceKnown : ready.regs.get? .x7 = some source :=
    (prepared_read base 17 s .x7 (by decide)).trans known
  have memory := read_from_register env (stable_after_prepared (base := base) (site := 17) start.frame)
    (r 7) source 120#64 8 (read_x7 ready source sourceKnown) (.inr rfl) allowed (fun _ => aligned)
  have evaluated := site17 ready _ memory
  have event : observe base (siteAt 17) s = observationAt base (siteAt 17) (some (.read (source + 120#64) 8)) := by
    change observationAt base (siteAt 17) ((s.regs.get? .x7).map (fun p => .read (p + 120#64) 8)) = _
    rw [known]
    rfl
  have run := start.written env (next := 18) .x30 _ (by decide) (by decide) rfl evaluated
  rw [event] at run
  exact run

theorem write18 {place : Placement} {initial s : Machine} {base : Address}
    {context table : Region} (env : ReplayEnvironment place initial base context table)
    (start : Cursor place table initial base 18 s) (source : Address) (known : s.regs.get? .x29 = some source)
    (allowed : authorizes context table (source + 120#64) 8)
    (aligned : (source + 120#64).toNat % 8 = 0) :
    let t := writeAdvanced base 18 s .x31 (mappedBytes (place.mapping s) (source + 120#64) 8)
    FramedReplay place table base s [observationAt base (siteAt 18) (some (.read (source + 120#64) 8))] t ∧
      Cursor place table initial base 19 t := by
  let ready := prepared base 18 s
  have sourceKnown : ready.regs.get? .x29 = some source :=
    (prepared_read base 18 s .x29 (by decide)).trans known
  have memory := read_from_register env (stable_after_prepared (base := base) (site := 18) start.frame)
    (r 29) source 120#64 8 (read_x29 ready source sourceKnown) (.inr rfl) allowed (fun _ => aligned)
  have evaluated := site18 ready _ memory
  have event : observe base (siteAt 18) s = observationAt base (siteAt 18) (some (.read (source + 120#64) 8)) := by
    change observationAt base (siteAt 18) ((s.regs.get? .x29).map (fun p => .read (p + 120#64) 8)) = _
    rw [known]
    rfl
  have run := start.written env (next := 19) .x31 _ (by decide) (by decide) rfl evaluated
  rw [event] at run
  exact run

theorem write29 {place : Placement} {initial s : Machine} {base : Address}
    {context table : Region} (env : ReplayEnvironment place initial base context table)
    (start : Cursor place table initial base 29 s) (source : Address) (known : s.regs.get? .x10 = some source)
    (allowed : authorizes context table (source + 24#64) 8)
    (aligned : (source + 24#64).toNat % 8 = 0) :
    let t := writeAdvanced base 29 s .x30 (mappedBytes (place.mapping s) (source + 24#64) 8)
    FramedReplay place table base s [observationAt base (siteAt 29) (some (.read (source + 24#64) 8))] t ∧
      Cursor place table initial base 30 t := by
  let ready := prepared base 29 s
  have sourceKnown : ready.regs.get? .x10 = some source :=
    (prepared_read base 29 s .x10 (by decide)).trans known
  have memory := read_from_register env (stable_after_prepared (base := base) (site := 29) start.frame)
    (r 10) source 24#64 8 (read_x10 ready source sourceKnown) (.inr rfl) allowed (fun _ => aligned)
  have evaluated := site29 ready _ memory
  have event : observe base (siteAt 29) s = observationAt base (siteAt 29) (some (.read (source + 24#64) 8)) := by
    change observationAt base (siteAt 29) ((s.regs.get? .x10).map (fun p => .read (p + 24#64) 8)) = _
    rw [known]
    rfl
  have run := start.written env (next := 30) .x30 _ (by decide) (by decide) rfl evaluated
  rw [event] at run
  exact run

theorem write3 {place : Placement} {initial s : Machine} {base : Address}
    {context table : Region} (env : ReplayEnvironment place initial base context table)
    (start : Cursor place table initial base 3 s) :
    let t := writeAdvanced base 3 s .x17 (1#64)
    FramedReplay place table base s [observationAt base (siteAt 3) none] t ∧ Cursor place table initial base 4 t := by
  let ready := prepared base 3 s
  have evaluated := site3 ready
  exact start.written env (next := 4) .x17 _ (by decide) (by decide) rfl evaluated

theorem write6 {place : Placement} {initial s : Machine} {base : Address}
    {context table : Region} (env : ReplayEnvironment place initial base context table)
    (start : Cursor place table initial base 6 s) :
    let t := writeAdvanced base 6 s .x17 (4096#64)
    FramedReplay place table base s [observationAt base (siteAt 6) none] t ∧ Cursor place table initial base 7 t := by
  let ready := prepared base 6 s
  have evaluated := site6 ready
  exact start.written env (next := 7) .x17 _ (by decide) (by decide) rfl evaluated

theorem write7 {place : Placement} {initial s : Machine} {base : Address}
    {context table : Region} (env : ReplayEnvironment place initial base context table)
    (start : Cursor place table initial base 7 s) (source : Address) (known : s.regs.get? .x17 = some source) :
    let t := writeAdvanced base 7 s .x17 (source + (-2000#64))
    FramedReplay place table base s [observationAt base (siteAt 7) none] t ∧ Cursor place table initial base 8 t := by
  let ready := prepared base 7 s
  have sourceKnown : ready.regs.get? .x17 = some source :=
    (prepared_read base 7 s .x17 (by decide)).trans known
  have evaluated := site7 ready source sourceKnown
  exact start.written env (next := 8) .x17 _ (by decide) (by decide) rfl evaluated

theorem write8 {place : Placement} {initial s : Machine} {base : Address}
    {context table : Region} (env : ReplayEnvironment place initial base context table)
    (start : Cursor place table initial base 8 s) (source : Address) (known : s.regs.get? .x7 = some source)
    (offset : Address) (modifier : s.regs.get? .x17 = some offset) :
    let t := writeAdvanced base 8 s .x7 (source + offset)
    FramedReplay place table base s [observationAt base (siteAt 8) none] t ∧ Cursor place table initial base 9 t := by
  let ready := prepared base 8 s
  have sourceKnown : ready.regs.get? .x7 = some source :=
    (prepared_read base 8 s .x7 (by decide)).trans known
  have offsetKnown : ready.regs.get? .x17 = some offset :=
    (prepared_read base 8 s .x17 (by decide)).trans modifier
  have evaluated := site8 ready source offset sourceKnown offsetKnown
  exact start.written env (next := 9) .x7 _ (by decide) (by decide) rfl evaluated

theorem write9 {place : Placement} {initial s : Machine} {base : Address}
    {context table : Region} (env : ReplayEnvironment place initial base context table)
    (start : Cursor place table initial base 9 s) :
    let t := writeAdvanced base 9 s .x28 (442#64)
    FramedReplay place table base s [observationAt base (siteAt 9) none] t ∧ Cursor place table initial base 10 t := by
  let ready := prepared base 9 s
  have evaluated := site9 ready
  exact start.written env (next := 10) .x28 _ (by decide) (by decide) rfl evaluated

theorem write10 {place : Placement} {initial s : Machine} {base : Address}
    {context table : Region} (env : ReplayEnvironment place initial base context table)
    (start : Cursor place table initial base 10 s) :
    let t := writeAdvanced base 10 s .x29 (0#64)
    FramedReplay place table base s [observationAt base (siteAt 10) none] t ∧ Cursor place table initial base 11 t := by
  let ready := prepared base 10 s
  have evaluated := site10 ready
  exact start.written env (next := 11) .x29 _ (by decide) (by decide) rfl evaluated

theorem write12 {place : Placement} {initial s : Machine} {base : Address}
    {context table : Region} (env : ReplayEnvironment place initial base context table)
    (start : Cursor place table initial base 12 s) :
    let t := writeAdvanced base 12 s .x17 (2#64)
    FramedReplay place table base s [observationAt base (siteAt 12) none] t ∧ Cursor place table initial base 13 t := by
  let ready := prepared base 12 s
  have evaluated := site12 ready
  exact start.written env (next := 13) .x17 _ (by decide) (by decide) rfl evaluated

theorem write20 {place : Placement} {initial s : Machine} {base : Address}
    {context table : Region} (env : ReplayEnvironment place initial base context table)
    (start : Cursor place table initial base 20 s) (source : Address) (known : s.regs.get? .x7 = some source) :
    let t := writeAdvanced base 20 s .x29 (source)
    FramedReplay place table base s [observationAt base (siteAt 20) none] t ∧ Cursor place table initial base 21 t := by
  let ready := prepared base 20 s
  have sourceKnown : ready.regs.get? .x7 = some source :=
    (prepared_read base 20 s .x7 (by decide)).trans known
  have evaluated := site20 ready source sourceKnown
  exact start.written env (next := 21) .x29 _ (by decide) (by decide) rfl evaluated

theorem write21 {place : Placement} {initial s : Machine} {base : Address}
    {context table : Region} (env : ReplayEnvironment place initial base context table)
    (start : Cursor place table initial base 21 s) (source : Address) (known : s.regs.get? .x7 = some source) :
    let t := writeAdvanced base 21 s .x7 (source + 448#64)
    FramedReplay place table base s [observationAt base (siteAt 21) none] t ∧ Cursor place table initial base 22 t := by
  let ready := prepared base 21 s
  have sourceKnown : ready.regs.get? .x7 = some source :=
    (prepared_read base 21 s .x7 (by decide)).trans known
  have evaluated := site21 ready source sourceKnown
  exact start.written env (next := 22) .x7 _ (by decide) (by decide) rfl evaluated

theorem write22 {place : Placement} {initial s : Machine} {base : Address}
    {context table : Region} (env : ReplayEnvironment place initial base context table)
    (start : Cursor place table initial base 22 s) (source : Address) (known : s.regs.get? .x28 = some source) :
    let t := writeAdvanced base 22 s .x28 (source + (-1#64))
    FramedReplay place table base s [observationAt base (siteAt 22) none] t ∧ Cursor place table initial base 23 t := by
  let ready := prepared base 22 s
  have sourceKnown : ready.regs.get? .x28 = some source :=
    (prepared_read base 22 s .x28 (by decide)).trans known
  have evaluated := site22 ready source sourceKnown
  exact start.written env (next := 23) .x28 _ (by decide) (by decide) rfl evaluated

theorem write25 {place : Placement} {initial s : Machine} {base : Address}
    {context table : Region} (env : ReplayEnvironment place initial base context table)
    (start : Cursor place table initial base 25 s) :
    let t := writeAdvanced base 25 s .x30 (1#64)
    FramedReplay place table base s [observationAt base (siteAt 25) none] t ∧ Cursor place table initial base 26 t := by
  let ready := prepared base 25 s
  have evaluated := site25 ready
  exact start.written env (next := 26) .x30 _ (by decide) (by decide) rfl evaluated

theorem branch4 {place : Placement} {initial s : Machine} {base : Address}
    {context table : Region} (env : ReplayEnvironment place initial base context table)
    (start : Cursor place table initial base 4 s) (a : Address) (known : s.regs.get? .x5 = some a) (b : Address) (other : s.regs.get? .x17 = some b) :
    let take := a ≠ b
    let t := if take then branchTo base 4 s (sitePC base 31) else advanced base 4 s
    FramedReplay place table base s [observationAt base (siteAt 4) none] t ∧
      Cursor place table initial base (if take then 31 else 5) t := by
  let ready := prepared base 4 s
  have leftKnown : ready.regs.get? .x5 = some a :=
    (prepared_read base 4 s .x5 (by decide)).trans known
  have rightKnown : ready.regs.get? .x17 = some b :=
    (prepared_read base 4 s .x17 (by decide)).trans other
  have target := branch_destination base 4 31 94#64 (by decide)
  have aligned : Sail.BitVec.access (sitePC base 4 + 94#64) 0 = 0#1 :=
    target.symm ▸ site_even base env.aligned 31
  have evaluated := site4 ready (sitePC base 4) a b rightKnown start.prepared_pc
    leftKnown aligned (start.compressed env)
  have outcome : (executeScalar (siteAt 4).scalar).run ready =
      .ok (.Retire_Success ()) (if a ≠ b then put ready .nextPC (sitePC base 31) else ready) := by
    rw [← target]
    exact evaluated
  exact start.conditional env (a ≠ b) (yes := 31) (no := 5) rfl outcome

theorem branch13 {place : Placement} {initial s : Machine} {base : Address}
    {context table : Region} (env : ReplayEnvironment place initial base context table)
    (start : Cursor place table initial base 13 s) (a : Address) (known : s.regs.get? .x30 = some a) (b : Address) (other : s.regs.get? .x17 = some b) :
    let take := a ≠ b
    let t := if take then branchTo base 13 s (sitePC base 21) else advanced base 13 s
    FramedReplay place table base s [observationAt base (siteAt 13) none] t ∧
      Cursor place table initial base (if take then 21 else 14) t := by
  let ready := prepared base 13 s
  have leftKnown : ready.regs.get? .x30 = some a :=
    (prepared_read base 13 s .x30 (by decide)).trans known
  have rightKnown : ready.regs.get? .x17 = some b :=
    (prepared_read base 13 s .x17 (by decide)).trans other
  have target := branch_destination base 13 21 30#64 (by decide)
  have aligned : Sail.BitVec.access (sitePC base 13 + 30#64) 0 = 0#1 :=
    target.symm ▸ site_even base env.aligned 21
  have evaluated := site13 ready (sitePC base 13) a b rightKnown start.prepared_pc
    leftKnown aligned (start.compressed env)
  have outcome : (executeScalar (siteAt 13).scalar).run ready =
      .ok (.Retire_Success ()) (if a ≠ b then put ready .nextPC (sitePC base 21) else ready) := by
    rw [← target]
    exact evaluated
  exact start.conditional env (a ≠ b) (yes := 21) (no := 14) rfl outcome

theorem branch15 {place : Placement} {initial s : Machine} {base : Address}
    {context table : Region} (env : ReplayEnvironment place initial base context table)
    (start : Cursor place table initial base 15 s) (a : Address) (known : s.regs.get? .x30 = some a) (b : Address) (other : s.regs.get? .x6 = some b) :
    let take := a ≠ b
    let t := if take then branchTo base 15 s (sitePC base 21) else advanced base 15 s
    FramedReplay place table base s [observationAt base (siteAt 15) none] t ∧
      Cursor place table initial base (if take then 21 else 16) t := by
  let ready := prepared base 15 s
  have leftKnown : ready.regs.get? .x30 = some a :=
    (prepared_read base 15 s .x30 (by decide)).trans known
  have rightKnown : ready.regs.get? .x6 = some b :=
    (prepared_read base 15 s .x6 (by decide)).trans other
  have target := branch_destination base 15 21 22#64 (by decide)
  have aligned : Sail.BitVec.access (sitePC base 15 + 22#64) 0 = 0#1 :=
    target.symm ▸ site_even base env.aligned 21
  have evaluated := site15 ready (sitePC base 15) a b rightKnown start.prepared_pc
    leftKnown aligned (start.compressed env)
  have outcome : (executeScalar (siteAt 15).scalar).run ready =
      .ok (.Retire_Success ()) (if a ≠ b then put ready .nextPC (sitePC base 21) else ready) := by
    rw [← target]
    exact evaluated
  exact start.conditional env (a ≠ b) (yes := 21) (no := 16) rfl outcome

theorem branch16 {place : Placement} {initial s : Machine} {base : Address}
    {context table : Region} (env : ReplayEnvironment place initial base context table)
    (start : Cursor place table initial base 16 s) (a : Address) (known : s.regs.get? .x29 = some a) :
    let take := a = 0#64
    let t := if take then branchTo base 16 s (sitePC base 20) else advanced base 16 s
    FramedReplay place table base s [observationAt base (siteAt 16) none] t ∧
      Cursor place table initial base (if take then 20 else 17) t := by
  let ready := prepared base 16 s
  have leftKnown : ready.regs.get? .x29 = some a :=
    (prepared_read base 16 s .x29 (by decide)).trans known
  have target := branch_destination base 16 20 16#64 (by decide)
  have aligned : Sail.BitVec.access (sitePC base 16 + 16#64) 0 = 0#1 :=
    target.symm ▸ site_even base env.aligned 20
  have evaluated := site16 ready (sitePC base 16) a start.prepared_pc
    leftKnown aligned (start.compressed env)
  have outcome : (executeScalar (siteAt 16).scalar).run ready =
      .ok (.Retire_Success ()) (if a = 0#64 then put ready .nextPC (sitePC base 20) else ready) := by
    rw [← target]
    exact evaluated
  exact start.conditional env (a = 0#64) (yes := 20) (no := 17) rfl outcome

theorem branch19 {place : Placement} {initial s : Machine} {base : Address}
    {context table : Region} (env : ReplayEnvironment place initial base context table)
    (start : Cursor place table initial base 19 s) (a : Address) (known : s.regs.get? .x30 = some a) (b : Address) (other : s.regs.get? .x31 = some b) :
    let take := a.toNat < b.toNat
    let t := if take then branchTo base 19 s (sitePC base 21) else advanced base 19 s
    FramedReplay place table base s [observationAt base (siteAt 19) none] t ∧
      Cursor place table initial base (if take then 21 else 20) t := by
  let ready := prepared base 19 s
  have leftKnown : ready.regs.get? .x30 = some a :=
    (prepared_read base 19 s .x30 (by decide)).trans known
  have rightKnown : ready.regs.get? .x31 = some b :=
    (prepared_read base 19 s .x31 (by decide)).trans other
  have target := branch_destination base 19 21 6#64 (by decide)
  have aligned : Sail.BitVec.access (sitePC base 19 + 6#64) 0 = 0#1 :=
    target.symm ▸ site_even base env.aligned 21
  have evaluated := site19 ready (sitePC base 19) a b rightKnown start.prepared_pc
    leftKnown aligned (start.compressed env)
  have outcome : (executeScalar (siteAt 19).scalar).run ready =
      .ok (.Retire_Success ()) (if a.toNat < b.toNat then put ready .nextPC (sitePC base 21) else ready) := by
    rw [← target]
    exact evaluated
  exact start.conditional env (a.toNat < b.toNat) (yes := 21) (no := 20) rfl outcome

theorem branch23 {place : Placement} {initial s : Machine} {base : Address}
    {context table : Region} (env : ReplayEnvironment place initial base context table)
    (start : Cursor place table initial base 23 s) (a : Address) (known : s.regs.get? .x28 = some a) :
    let take := a ≠ 0#64
    let t := if take then branchTo base 23 s (sitePC base 11) else advanced base 23 s
    FramedReplay place table base s [observationAt base (siteAt 23) none] t ∧
      Cursor place table initial base (if take then 11 else 24) t := by
  let ready := prepared base 23 s
  have leftKnown : ready.regs.get? .x28 = some a :=
    (prepared_read base 23 s .x28 (by decide)).trans known
  have target := branch_destination base 23 11 (-42#64) (by decide)
  have aligned : Sail.BitVec.access (sitePC base 23 + (-42#64)) 0 = 0#1 :=
    target.symm ▸ site_even base env.aligned 11
  have evaluated := site23 ready (sitePC base 23) a start.prepared_pc
    leftKnown aligned (start.compressed env)
  have outcome : (executeScalar (siteAt 23).scalar).run ready =
      .ok (.Retire_Success ()) (if a ≠ 0#64 then put ready .nextPC (sitePC base 11) else ready) := by
    rw [← target]
    exact evaluated
  exact start.conditional env (a ≠ 0#64) (yes := 11) (no := 24) rfl outcome

theorem branch24 {place : Placement} {initial s : Machine} {base : Address}
    {context table : Region} (env : ReplayEnvironment place initial base context table)
    (start : Cursor place table initial base 24 s) (a : Address) (known : s.regs.get? .x29 = some a) :
    let take := a = 0#64
    let t := if take then branchTo base 24 s (sitePC base 31) else advanced base 24 s
    FramedReplay place table base s [observationAt base (siteAt 24) none] t ∧
      Cursor place table initial base (if take then 31 else 25) t := by
  let ready := prepared base 24 s
  have leftKnown : ready.regs.get? .x29 = some a :=
    (prepared_read base 24 s .x29 (by decide)).trans known
  have target := branch_destination base 24 31 26#64 (by decide)
  have aligned : Sail.BitVec.access (sitePC base 24 + 26#64) 0 = 0#1 :=
    target.symm ▸ site_even base env.aligned 31
  have evaluated := site24 ready (sitePC base 24) a start.prepared_pc
    leftKnown aligned (start.compressed env)
  have outcome : (executeScalar (siteAt 24).scalar).run ready =
      .ok (.Retire_Success ()) (if a = 0#64 then put ready .nextPC (sitePC base 31) else ready) := by
    rw [← target]
    exact evaluated
  exact start.conditional env (a = 0#64) (yes := 31) (no := 25) rfl outcome

end Discv5.Model.NodeRemove.RISCV64
