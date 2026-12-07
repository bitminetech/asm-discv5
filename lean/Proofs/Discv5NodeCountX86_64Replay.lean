import Proofs.Discv5NodeCountX86_64

namespace Discv5.Model.NodeCount.X86_64

open X86 Discv5.Baseline
open Discv5.Reference.NodeCount

set_option maxHeartbeats 1600000
set_option maxRecDepth 4000

theorem Replay.trans {base : Address} {a b c : Cpu} {first second : List Observation}
    (head : Replay base a first b) (tail : Replay base b second c) :
    Replay base a (first ++ second) c := by
  induction head with
  | done => exact tail
  | next site here live fetched _ ih => exact .next site here live fetched (ih tail)

inductive FramedReplay (base : Address) : Cpu → List Observation → Cpu → Prop where
  | done (s : Cpu) : FramedReplay base s [] s
  | next {s t final : Cpu} {event : Observation} {tail : List Observation}
      (step : Replay base s [event] t) (frame : Preserves s t)
      (rest : FramedReplay base t tail final) : FramedReplay base s (event :: tail) final

theorem FramedReplay.trans {base : Address} {a b c : Cpu} {first second : List Observation}
    (head : FramedReplay base a first b) (tail : FramedReplay base b second c) :
    FramedReplay base a (first ++ second) c := by
  induction head with
  | done => exact tail
  | next step frame _ ih => exact .next step frame (ih tail)

theorem FramedReplay.raw {base : Address} {s t : Cpu} {trace : List Observation}
    (run : FramedReplay base s trace t) : Replay base s trace t := by
  induction run with
  | done => exact .done _
  | next step _ _ ih => exact step.trans ih

theorem FramedReplay.kept {base : Address} {s t : Cpu} {trace : List Observation}
    (run : FramedReplay base s trace t) : Preserves s t := by
  induction run with
  | done => exact rfl
  | next _ frame _ ih => exact frame.trans ih

structure Cursor (base : Address) (site : Fin 31) (s : Cpu) : Prop where
  image : ImageLoaded base s.mem
  here : s.rip = sitePC base site
  live : s.ms = none

theorem Cursor.step {base : Address} {site : Fin 31} {s : Cpu}
    (start : Cursor base site s) (frame : Preserves s (retire site s)) :
    FramedReplay base s [observe (instructionAt site) s] (retire site s) :=
  .next (.next site start.here start.live (fetch_instruction start.image site start.here) (.done _)) frame (.done _)

theorem Cursor.move {base : Address} {here next : Fin 31} {s : Cpu} {regs : Regs} {ip : Address}
    (start : Cursor base here s) (effect : Effect s (retire here s) regs ip)
    (destination : ip = sitePC base next) :
    Cursor base next (retire here s) :=
  ⟨effect.frame.memory.symm ▸ start.image, effect.pc.trans destination, effect.frame.live.trans start.live⟩

theorem Cursor.forward {base : Address} {here next : Fin 31} {s : Cpu} {regs : Regs} {width : Nat}
    (start : Cursor base here s) (effect : Effect s (retire here s) regs (s.rip + BitVec.ofNat 64 width))
    (adjacent : offsets[here.val]! + width = offsets[next.val]!) :
    Cursor base next (retire here s) := by
  apply start.move effect
  rw [start.here, sitePC, sitePC, BitVec.add_assoc, ← BitVec.ofNat_add, adjacent]

theorem at_observation {base : Address} {site : Fin 31} {s : Cpu} {expected : Option DataRead}
    (start : Cursor base site s) (frame : Preserves s (retire site s))
    (event : observe (instructionAt site) s = (s.rip, expected)) :
    FramedReplay base s [(sitePC base site, expected)] (retire site s) := by
  have fetched := start.step frame
  rw [event, start.here] at fetched
  exact fetched

theorem at_target (base : Address) (here target : Fin 31) (delta : Address)
    (width : Nat) (distance : BitVec.ofNat 64 offsets[here.val]! + BitVec.ofNat 64 width + delta =
      BitVec.ofNat 64 offsets[target.val]!) :
    sitePC base here + BitVec.ofNat 64 width + delta = sitePC base target := by
  unfold sitePC
  rw [BitVec.add_assoc, BitVec.add_assoc, ← BitVec.add_assoc (BitVec.ofNat 64 offsets[here.val]!), distance]

theorem at_fall (base : Address) (here next : Fin 31)
    (adjacent : offsets[here.val]! + 2 = offsets[next.val]!) :
    sitePC base here + 2#64 = sitePC base next := by
  change sitePC base here + BitVec.ofNat 64 2 = _
  rw [sitePC, sitePC, BitVec.add_assoc, ← BitVec.ofNat_add, adjacent]

theorem conditional {base : Address} {here taken next : Fin 31} {s : Cpu}
    (start : Cursor base here s) (cc : Cc) (delta : Address)
    (instruction : instructionAt here = ⟨.jcc cc delta, 2⟩)
    (target : sitePC base here + 2#64 + delta = sitePC base taken)
    (fall : sitePC base here + 2#64 = sitePC base next)
    (canonicalTaken : canonical (sitePC base taken) = true) :
    let dst := if cc.eval s.flags then taken else next
    FramedReplay base s [(sitePC base here, none)] (retire here s) ∧
      Cursor base dst (retire here s) ∧ (retire here s).regs = s.regs := by
  have dest : s.rip + BitVec.ofNat 64 2 + delta = sitePC base taken := start.here.symm ▸ target
  have effect := branch s cc 2 delta (sitePC base taken) start.live dest canonicalTaken
  rw [← instruction] at effect
  refine ⟨at_observation start effect.frame ?_, start.move effect ?_, effect.registers⟩
  · rw [instruction]
    rfl
  · cases decision : cc.eval s.flags
    · simp only [Bool.false_eq_true, if_false]
      exact start.here.symm ▸ fall
    · simp only [if_true]

theorem branch8 {base : Address} {s : Cpu} (start : Cursor base 8 s)
    (canonicalSites : ∀ site : Fin 31, canonical (sitePC base site) = true) :
    let dst : Fin 31 := if Cc.ne.eval s.flags then 13 else 9
    FramedReplay base s [(sitePC base 8, none)] (retire 8 s) ∧
      Cursor base dst (retire 8 s) ∧ (retire 8 s).regs = s.regs :=
  conditional start .ne 10#64 rfl (at_target base 8 13 10#64 2 (by decide))
    (at_fall base 8 9 rfl) (canonicalSites 13)

theorem branch10 {base : Address} {s : Cpu} (start : Cursor base 10 s)
    (canonicalSites : ∀ site : Fin 31, canonical (sitePC base site) = true) :
    let dst : Fin 31 := if Cc.ne.eval s.flags then 25 else 11
    FramedReplay base s [(sitePC base 10, none)] (retire 10 s) ∧
      Cursor base dst (retire 10 s) ∧ (retire 10 s).regs = s.regs :=
  conditional start .ne 41#64 rfl (at_target base 10 25 41#64 2 (by decide))
    (at_fall base 10 11 rfl) (canonicalSites 25)

theorem branch14 {base : Address} {s : Cpu} (start : Cursor base 14 s)
    (canonicalSites : ∀ site : Fin 31, canonical (sitePC base site) = true) :
    let dst : Fin 31 := if Cc.ne.eval s.flags then 25 else 15
    FramedReplay base s [(sitePC base 14, none)] (retire 14 s) ∧
      Cursor base dst (retire 14 s) ∧ (retire 14 s).regs = s.regs :=
  conditional start .ne 31#64 rfl (at_target base 14 25 31#64 2 (by decide))
    (at_fall base 14 15 rfl) (canonicalSites 25)

theorem branch17 {base : Address} {s : Cpu} (start : Cursor base 17 s)
    (canonicalSites : ∀ site : Fin 31, canonical (sitePC base site) = true) :
    let dst : Fin 31 := if Cc.ne.eval s.flags then 25 else 18
    FramedReplay base s [(sitePC base 17, none)] (retire 17 s) ∧
      Cursor base dst (retire 17 s) ∧ (retire 17 s).regs = s.regs :=
  conditional start .ne 21#64 rfl (at_target base 17 25 21#64 2 (by decide))
    (at_fall base 17 18 rfl) (canonicalSites 25)

theorem branch20 {base : Address} {s : Cpu} (start : Cursor base 20 s)
    (canonicalSites : ∀ site : Fin 31, canonical (sitePC base site) = true) :
    let dst : Fin 31 := if Cc.e.eval s.flags then 24 else 21
    FramedReplay base s [(sitePC base 20, none)] (retire 20 s) ∧
      Cursor base dst (retire 20 s) ∧ (retire 20 s).regs = s.regs :=
  conditional start .e 10#64 rfl (at_target base 20 24 10#64 2 (by decide))
    (at_fall base 20 21 rfl) (canonicalSites 24)

theorem branch23 {base : Address} {s : Cpu} (start : Cursor base 23 s)
    (canonicalSites : ∀ site : Fin 31, canonical (sitePC base site) = true) :
    let dst : Fin 31 := if Cc.ae.eval s.flags then 25 else 24
    FramedReplay base s [(sitePC base 23, none)] (retire 23 s) ∧
      Cursor base dst (retire 23 s) ∧ (retire 23 s).regs = s.regs :=
  conditional start .ae 3#64 rfl (at_target base 23 25 3#64 2 (by decide))
    (at_fall base 23 24 rfl) (canonicalSites 25)

theorem branch27 {base : Address} {s : Cpu} (start : Cursor base 27 s)
    (canonicalSites : ∀ site : Fin 31, canonical (sitePC base site) = true) :
    let dst : Fin 31 := if Cc.ne.eval s.flags then 6 else 28
    FramedReplay base s [(sitePC base 27, none)] (retire 27 s) ∧
      Cursor base dst (retire 27 s) ∧ (retire 27 s).regs = s.regs :=
  conditional start .ne (-67#64) rfl (at_target base 27 6 (-67#64) 2 (by decide))
    (at_fall base 27 28 rfl) (canonicalSites 6)

theorem jump12 {base : Address} {s : Cpu} (start : Cursor base 12 s)
    (canonicalSites : ∀ site : Fin 31, canonical (sitePC base site) = true) :
    FramedReplay base s [(sitePC base 12, none)] (retire 12 s) ∧
      Cursor base 25 (retire 12 s) ∧ (retire 12 s).regs = s.regs := by
  have target : s.rip + 2#64 + 36#64 = sitePC base 25 := start.here.symm ▸
    at_target base 12 25 36 2 (by decide)
  have effect := jump s start.live (target.symm ▸ canonicalSites 25)
  exact ⟨at_observation start effect.frame rfl, start.move effect target, effect.registers⟩

theorem observe0 (s : Cpu) :
    observe (instructionAt 0) s = (s.rip, some (.input (s.regs.rdi + 8#64) 8)) := by
  change (s.rip, some (DataRead.input (({base := some .rdi, disp := 8} : Ea).addr s _) 8)) = _
  simp [Ea.addr, Ea.offset, Regs.get]

theorem observe6 (s : Cpu) :
    observe (instructionAt 6) s = (s.rip, some (.input (s.regs.r8 + 104#64) 1)) := by
  change (s.rip, some (DataRead.input (({base := some .r8, disp := 104} : Ea).addr s _) 1)) = _
  simp [Ea.addr, Ea.offset, Regs.get]

theorem observe15 (s : Cpu) :
    observe (instructionAt 15) s = (s.rip, some (.input (s.regs.r8 + 105#64) 1)) := by
  change (s.rip, some (DataRead.input (({base := some .r8, disp := 105} : Ea).addr s _) 1)) = _
  simp [Ea.addr, Ea.offset, Regs.get]

theorem observe21 (s : Cpu) :
    observe (instructionAt 21) s = (s.rip, some (.input (s.regs.r8 + 120#64) 8)) := by
  change (s.rip, some (DataRead.input (({base := some .r8, disp := 120} : Ea).addr s _) 8)) = _
  simp [Ea.addr, Ea.offset, Regs.get]

theorem observe22 (s : Cpu) :
    observe (instructionAt 22) s = (s.rip, some (.input (s.regs.r11 + 120#64) 8)) := by
  change (s.rip, some (DataRead.input (({base := some .r11, disp := 120} : Ea).addr s _) 8)) = _
  simp [Ea.addr, Ea.offset, Regs.get]

end Discv5.Model.NodeCount.X86_64
