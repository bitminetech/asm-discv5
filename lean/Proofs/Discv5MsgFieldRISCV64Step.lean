import Proofs.Discv5MsgFieldRISCV64Replay

namespace Discv5.Model.MsgField.RISCV64

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM
open Discv5.LoadBE.RISCV64 (Machine Site)

set_option maxRecDepth 20000
set_option maxHeartbeats 3500000

theorem site_even (base : Address) (aligned : base.toNat % 4 = 0) (site : Fin 19) :
    Sail.BitVec.access (sitePC base site) 0 = 0#1 := by
  apply aligned_offset base (by omega)
  exact (site_bounds (site_member site)).2.1

theorem branch_destination (base : Address) (site target : Fin 19) (jump : Address)
    (offsets : BitVec.ofNat 64 (siteAt site).offset + jump =
      BitVec.ofNat 64 (siteAt target).offset) :
    sitePC base site + jump = sitePC base target := by
  simp only [sitePC, BitVec.add_assoc, offsets]

theorem Cursor.conditional {mapping : LinuxMapping} {initial s : Machine} {base : Address}
    {context table : Region} {site yes no : Fin 19}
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
    (start : Cursor initial base 0 s) :
    let t := writeAdvanced base 0 s .x17 (24576#64)
    FramedReplay base s [observationAt base (siteAt 0) (none)] t ∧ Cursor initial base 1 t := by
  let ready := prepared base 0 s
  have evaluated := site0 ready
  have run := start.written env (next := 1) .x17 _ (by decide) (by decide) rfl evaluated
  exact run

theorem write1 {mapping : LinuxMapping} {initial s : Machine} {base : Address}
    {context table : Region} (env : ReplayEnvironment mapping initial base context table)
    (start : Cursor initial base 1 s) (source : Address) (known : s.regs.get? .x17 = some source) :
    let t := writeAdvanced base 1 s .x17 (source + (-800#64))
    FramedReplay base s [observationAt base (siteAt 1) (none)] t ∧ Cursor initial base 2 t := by
  let ready := prepared base 1 s
  have sourceKnown : ready.regs.get? .x17 = some source :=
    (prepared_read base 1 s .x17 (by decide)).trans known
  have evaluated := site1 ready source sourceKnown
  have run := start.written env (next := 2) .x17 _ (by decide) (by decide) rfl evaluated
  exact run

theorem write2 {mapping : LinuxMapping} {initial s : Machine} {base : Address}
    {context table : Region} (env : ReplayEnvironment mapping initial base context table)
    (start : Cursor initial base 2 s) (source : Address) (known : s.regs.get? .x10 = some source) (other : Address) (modified : s.regs.get? .x17 = some other) :
    let t := writeAdvanced base 2 s .x5 (source + other)
    FramedReplay base s [observationAt base (siteAt 2) (none)] t ∧ Cursor initial base 3 t := by
  let ready := prepared base 2 s
  have sourceKnown : ready.regs.get? .x10 = some source :=
    (prepared_read base 2 s .x10 (by decide)).trans known
  have otherKnown : ready.regs.get? .x17 = some other :=
    (prepared_read base 2 s .x17 (by decide)).trans modified
  have evaluated := site2 ready source other sourceKnown otherKnown
  have run := start.written env (next := 3) .x5 _ (by decide) (by decide) rfl evaluated
  exact run

theorem write3 {mapping : LinuxMapping} {initial s : Machine} {base : Address}
    {context table : Region} (env : ReplayEnvironment mapping initial base context table)
    (start : Cursor initial base 3 s) (source : Address) (known : s.regs.get? .x5 = some source)
    (allowed : authorizes context table (source + 8#64) 8)
    (aligned : (source + 8#64).toNat % 8 = 0) :
    let t := writeAdvanced base 3 s .x6 (mappedBytes mapping (source + 8#64) 8)
    FramedReplay base s [observationAt base (siteAt 3) (some (source + 8#64, 8))] t ∧ Cursor initial base 4 t := by
  let ready := prepared base 3 s
  have sourceKnown : ready.regs.get? .x5 = some source :=
    (prepared_read base 3 s .x5 (by decide)).trans known
  have memory := read_from_register env (start.frame.trans (prepared_preserves base 3 s))
    (r 5) source 8#64 8 (read_x5 ready source sourceKnown) (.inr rfl) allowed (fun _ => aligned)
  have evaluated := site3 ready _ memory
  have event : observe base (siteAt 3) s = observationAt base (siteAt 3) (some (source + 8#64, 8)) := by
    change observationAt base (siteAt 3) ((s.regs.get? .x5).map (fun p => (p + 8#64, 8))) = _
    rw [known]
    rfl
  have run := start.written env (next := 4) .x6 _ (by decide) (by decide) rfl evaluated
  rw [event] at run
  exact run

theorem write4 {mapping : LinuxMapping} {initial s : Machine} {base : Address}
    {context table : Region} (env : ReplayEnvironment mapping initial base context table)
    (start : Cursor initial base 4 s) (source : Address) (known : s.regs.get? .x5 = some source) (other : Address) (modified : s.regs.get? .x6 = some other) :
    let t := writeAdvanced base 4 s .x5 (source + other)
    FramedReplay base s [observationAt base (siteAt 4) (none)] t ∧ Cursor initial base 5 t := by
  let ready := prepared base 4 s
  have sourceKnown : ready.regs.get? .x5 = some source :=
    (prepared_read base 4 s .x5 (by decide)).trans known
  have otherKnown : ready.regs.get? .x6 = some other :=
    (prepared_read base 4 s .x6 (by decide)).trans modified
  have evaluated := site4 ready source other sourceKnown otherKnown
  have run := start.written env (next := 5) .x5 _ (by decide) (by decide) rfl evaluated
  exact run

theorem write5 {mapping : LinuxMapping} {initial s : Machine} {base : Address}
    {context table : Region} (env : ReplayEnvironment mapping initial base context table)
    (start : Cursor initial base 5 s) (source : Address) (known : s.regs.get? .x5 = some source)
    (allowed : authorizes context table (source + 24#64) 8)
    (aligned : (source + 24#64).toNat % 8 = 0) :
    let t := writeAdvanced base 5 s .x7 (mappedBytes mapping (source + 24#64) 8)
    FramedReplay base s [observationAt base (siteAt 5) (some (source + 24#64, 8))] t ∧ Cursor initial base 6 t := by
  let ready := prepared base 5 s
  have sourceKnown : ready.regs.get? .x5 = some source :=
    (prepared_read base 5 s .x5 (by decide)).trans known
  have memory := read_from_register env (start.frame.trans (prepared_preserves base 5 s))
    (r 5) source 24#64 8 (read_x5 ready source sourceKnown) (.inr rfl) allowed (fun _ => aligned)
  have evaluated := site5 ready _ memory
  have event : observe base (siteAt 5) s = observationAt base (siteAt 5) (some (source + 24#64, 8)) := by
    change observationAt base (siteAt 5) ((s.regs.get? .x5).map (fun p => (p + 24#64, 8))) = _
    rw [known]
    rfl
  have run := start.written env (next := 6) .x7 _ (by decide) (by decide) rfl evaluated
  rw [event] at run
  exact run

theorem write6 {mapping : LinuxMapping} {initial s : Machine} {base : Address}
    {context table : Region} (env : ReplayEnvironment mapping initial base context table)
    (start : Cursor initial base 6 s) :
    let t := writeAdvanced base 6 s .x6 (1#64)
    FramedReplay base s [observationAt base (siteAt 6) (none)] t ∧ Cursor initial base 7 t := by
  let ready := prepared base 6 s
  have evaluated := site6 ready
  have run := start.written env (next := 7) .x6 _ (by decide) (by decide) rfl evaluated
  exact run

theorem write8 {mapping : LinuxMapping} {initial s : Machine} {base : Address}
    {context table : Region} (env : ReplayEnvironment mapping initial base context table)
    (start : Cursor initial base 8 s) (source : Address) (known : s.regs.get? .x6 = some source) :
    let t := writeAdvanced base 8 s .x28 (source <<< (5 : Nat))
    FramedReplay base s [observationAt base (siteAt 8) (none)] t ∧ Cursor initial base 9 t := by
  let ready := prepared base 8 s
  have sourceKnown : ready.regs.get? .x6 = some source :=
    (prepared_read base 8 s .x6 (by decide)).trans known
  have evaluated := site8 ready source sourceKnown
  have run := start.written env (next := 9) .x28 _ (by decide) (by decide) rfl evaluated
  exact run

theorem write9 {mapping : LinuxMapping} {initial s : Machine} {base : Address}
    {context table : Region} (env : ReplayEnvironment mapping initial base context table)
    (start : Cursor initial base 9 s) (source : Address) (known : s.regs.get? .x28 = some source) (other : Address) (modified : s.regs.get? .x5 = some other) :
    let t := writeAdvanced base 9 s .x28 (source + other)
    FramedReplay base s [observationAt base (siteAt 9) (none)] t ∧ Cursor initial base 10 t := by
  let ready := prepared base 9 s
  have sourceKnown : ready.regs.get? .x28 = some source :=
    (prepared_read base 9 s .x28 (by decide)).trans known
  have otherKnown : ready.regs.get? .x5 = some other :=
    (prepared_read base 9 s .x5 (by decide)).trans modified
  have evaluated := site9 ready source other sourceKnown otherKnown
  have run := start.written env (next := 10) .x28 _ (by decide) (by decide) rfl evaluated
  exact run

theorem write11 {mapping : LinuxMapping} {initial s : Machine} {base : Address}
    {context table : Region} (env : ReplayEnvironment mapping initial base context table)
    (start : Cursor initial base 11 s) (source : Address) (known : s.regs.get? .x11 = some source) :
    let t := writeAdvanced base 11 s .x11 (source + (-1#64))
    FramedReplay base s [observationAt base (siteAt 11) (none)] t ∧ Cursor initial base 12 t := by
  let ready := prepared base 11 s
  have sourceKnown : ready.regs.get? .x11 = some source :=
    (prepared_read base 11 s .x11 (by decide)).trans known
  have evaluated := site11 ready source sourceKnown
  have run := start.written env (next := 12) .x11 _ (by decide) (by decide) rfl evaluated
  exact run

theorem write12 {mapping : LinuxMapping} {initial s : Machine} {base : Address}
    {context table : Region} (env : ReplayEnvironment mapping initial base context table)
    (start : Cursor initial base 12 s) (source : Address) (known : s.regs.get? .x28 = some source)
    (allowed : authorizes context table (source + 24#64) 8)
    (aligned : (source + 24#64).toNat % 8 = 0) :
    let t := writeAdvanced base 12 s .x29 (mappedBytes mapping (source + 24#64) 8)
    FramedReplay base s [observationAt base (siteAt 12) (some (source + 24#64, 8))] t ∧ Cursor initial base 13 t := by
  let ready := prepared base 12 s
  have sourceKnown : ready.regs.get? .x28 = some source :=
    (prepared_read base 12 s .x28 (by decide)).trans known
  have memory := read_from_register env (start.frame.trans (prepared_preserves base 12 s))
    (r 28) source 24#64 8 (read_x28 ready source sourceKnown) (.inr rfl) allowed (fun _ => aligned)
  have evaluated := site12 ready _ memory
  have event : observe base (siteAt 12) s = observationAt base (siteAt 12) (some (source + 24#64, 8)) := by
    change observationAt base (siteAt 12) ((s.regs.get? .x28).map (fun p => (p + 24#64, 8))) = _
    rw [known]
    rfl
  have run := start.written env (next := 13) .x29 _ (by decide) (by decide) rfl evaluated
  rw [event] at run
  exact run

theorem write13 {mapping : LinuxMapping} {initial s : Machine} {base : Address}
    {context table : Region} (env : ReplayEnvironment mapping initial base context table)
    (start : Cursor initial base 13 s) (source : Address) (known : s.regs.get? .x6 = some source) (other : Address) (modified : s.regs.get? .x29 = some other) :
    let t := writeAdvanced base 13 s .x6 (source + other)
    FramedReplay base s [observationAt base (siteAt 13) (none)] t ∧ Cursor initial base 14 t := by
  let ready := prepared base 13 s
  have sourceKnown : ready.regs.get? .x6 = some source :=
    (prepared_read base 13 s .x6 (by decide)).trans known
  have otherKnown : ready.regs.get? .x29 = some other :=
    (prepared_read base 13 s .x29 (by decide)).trans modified
  have evaluated := site13 ready source other sourceKnown otherKnown
  have run := start.written env (next := 14) .x6 _ (by decide) (by decide) rfl evaluated
  exact run

theorem write15 {mapping : LinuxMapping} {initial s : Machine} {base : Address}
    {context table : Region} (env : ReplayEnvironment mapping initial base context table)
    (start : Cursor initial base 15 s) :
    let t := writeAdvanced base 15 s .x10 (0#64)
    FramedReplay base s [observationAt base (siteAt 15) (none)] t ∧ Cursor initial base 16 t := by
  let ready := prepared base 15 s
  have evaluated := site15 ready
  have run := start.written env (next := 16) .x10 _ (by decide) (by decide) rfl evaluated
  exact run

theorem write17 {mapping : LinuxMapping} {initial s : Machine} {base : Address}
    {context table : Region} (env : ReplayEnvironment mapping initial base context table)
    (start : Cursor initial base 17 s) (source : Address) (known : s.regs.get? .x28 = some source) :
    let t := writeAdvanced base 17 s .x10 (source)
    FramedReplay base s [observationAt base (siteAt 17) (none)] t ∧ Cursor initial base 18 t := by
  let ready := prepared base 17 s
  have sourceKnown : ready.regs.get? .x28 = some source :=
    (prepared_read base 17 s .x28 (by decide)).trans known
  have evaluated := site17 ready source sourceKnown
  have run := start.written env (next := 18) .x10 _ (by decide) (by decide) rfl evaluated
  exact run

theorem branch7 {mapping : LinuxMapping} {initial s : Machine} {base : Address}
    {context table : Region} (env : ReplayEnvironment mapping initial base context table)
    (start : Cursor initial base 7 s) (a : Address) (known : s.regs.get? .x6 = some a) (b : Address) (other : s.regs.get? .x7 = some b) :
    let take := b.toNat ≤ a.toNat
    let t := if take then branchTo base 7 s (sitePC base 15) else advanced base 7 s
    FramedReplay base s [observationAt base (siteAt 7) none] t ∧
      Cursor initial base (if take then 15 else 8) t := by
  let ready := prepared base 7 s
  have leftKnown : ready.regs.get? .x6 = some a :=
    (prepared_read base 7 s .x6 (by decide)).trans known
  have target := branch_destination base 7 15 22#64 (by decide)
  have aligned : Sail.BitVec.access (sitePC base 7 + 22#64) 0 = 0#1 :=
    target.symm ▸ site_even base env.aligned 15
  have rightKnown : ready.regs.get? .x7 = some b :=
    (prepared_read base 7 s .x7 (by decide)).trans other
  have evaluated := site7 ready (sitePC base 7) a b rightKnown start.prepared_pc
    leftKnown aligned (start.compressed env)
  have outcome : (executeScalar (siteAt 7).scalar).run ready =
      .ok (.Retire_Success ()) (if b.toNat ≤ a.toNat then put ready .nextPC (sitePC base 15) else ready) := by
    rw [← target]
    exact evaluated
  exact start.conditional env (b.toNat ≤ a.toNat) (yes := 15) (no := 8) rfl outcome

theorem branch10 {mapping : LinuxMapping} {initial s : Machine} {base : Address}
    {context table : Region} (env : ReplayEnvironment mapping initial base context table)
    (start : Cursor initial base 10 s) (a : Address) (known : s.regs.get? .x11 = some a) :
    let take := a = 0#64
    let t := if take then branchTo base 10 s (sitePC base 17) else advanced base 10 s
    FramedReplay base s [observationAt base (siteAt 10) none] t ∧
      Cursor initial base (if take then 17 else 11) t := by
  let ready := prepared base 10 s
  have leftKnown : ready.regs.get? .x11 = some a :=
    (prepared_read base 10 s .x11 (by decide)).trans known
  have target := branch_destination base 10 17 16#64 (by decide)
  have aligned : Sail.BitVec.access (sitePC base 10 + 16#64) 0 = 0#1 :=
    target.symm ▸ site_even base env.aligned 17
  have evaluated := site10 ready (sitePC base 10) a start.prepared_pc
    leftKnown aligned (start.compressed env)
  have outcome : (executeScalar (siteAt 10).scalar).run ready =
      .ok (.Retire_Success ()) (if a = 0#64 then put ready .nextPC (sitePC base 17) else ready) := by
    rw [← target]
    exact evaluated
  exact start.conditional env (a = 0#64) (yes := 17) (no := 11) rfl outcome

theorem jump14 {mapping : LinuxMapping} {initial s : Machine} {base : Address}
    {context table : Region} (env : ReplayEnvironment mapping initial base context table)
    (start : Cursor initial base 14 s) :
    let t := branchTo base 14 s (sitePC base 7)
    FramedReplay base s [observationAt base (siteAt 14) none] t ∧ Cursor initial base 7 t := by
  let ready := prepared base 14 s
  have target := branch_destination base 14 7 (-20#64) (by decide)
  have aligned : Sail.BitVec.access (sitePC base 14 + (-20#64)) 0 = 0#1 :=
    target.symm ▸ site_even base env.aligned 7
  have evaluated := site14 ready (sitePC base 14) (sequentialTarget base 14) start.prepared_pc
    (read_put s .nextPC _) aligned (start.compressed env)
  have execution : (executeScalar (siteAt 14).scalar).run ready =
      .ok (.Retire_Success ()) (put ready .nextPC (sitePC base 7)) := by
    rw [← target]
    exact evaluated
  exact start.branched env execution

end Discv5.Model.MsgField.RISCV64
