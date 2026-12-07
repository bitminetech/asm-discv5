import Proofs.Discv5ResultRecordX86_64

namespace Discv5.Model.ResultRecord.X86_64

open X86 Discv5.Baseline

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

structure Cursor (base : Address) (site : Fin 9) (s : Cpu) : Prop where
  image : ImageLoaded base s.mem
  here : s.rip = sitePC base site
  live : s.ms = none

theorem Cursor.step {base : Address} {site : Fin 9} {s : Cpu}
    (start : Cursor base site s) (frame : Preserves s (retire site s)) :
    FramedReplay base s [observe (instructionAt site) s] (retire site s) :=
  .next (.next site start.here start.live (fetch_instruction start.image site start.here) (.done _)) frame (.done _)

theorem Cursor.move {base : Address} {here next : Fin 9} {s : Cpu} {regs : Regs} {ip : Address}
    (start : Cursor base here s) (effect : Effect s (retire here s) regs ip)
    (destination : ip = sitePC base next) :
    Cursor base next (retire here s) :=
  ⟨effect.frame.memory.symm ▸ start.image, effect.pc.trans destination, effect.frame.live.trans start.live⟩

theorem Cursor.forward {base : Address} {here next : Fin 9} {s : Cpu} {regs : Regs} {width : Nat}
    (start : Cursor base here s) (effect : Effect s (retire here s) regs (s.rip + BitVec.ofNat 64 width))
    (adjacent : offsets[here.val]! + width = offsets[next.val]!) :
    Cursor base next (retire here s) := by
  apply start.move effect
  rw [start.here, sitePC, sitePC, BitVec.add_assoc, ← BitVec.ofNat_add, adjacent]

theorem at_observation {base : Address} {site : Fin 9} {s : Cpu} {expected : Option DataRead}
    (start : Cursor base site s) (frame : Preserves s (retire site s))
    (event : observe (instructionAt site) s = (s.rip, expected)) :
    FramedReplay base s [(sitePC base site, expected)] (retire site s) := by
  have fetched := start.step frame
  rw [event, start.here] at fetched
  exact fetched

theorem at_target (base : Address) (here target : Fin 9) (delta : Address)
    (width : Nat) (distance : BitVec.ofNat 64 offsets[here.val]! + BitVec.ofNat 64 width + delta =
      BitVec.ofNat 64 offsets[target.val]!) :
    sitePC base here + BitVec.ofNat 64 width + delta = sitePC base target := by
  unfold sitePC
  rw [BitVec.add_assoc, BitVec.add_assoc, ← BitVec.add_assoc (BitVec.ofNat 64 offsets[here.val]!), distance]

theorem at_fall (base : Address) (here next : Fin 9)
    (adjacent : offsets[here.val]! + 2 = offsets[next.val]!) :
    sitePC base here + 2#64 = sitePC base next := by
  change sitePC base here + BitVec.ofNat 64 2 = _
  rw [sitePC, sitePC, BitVec.add_assoc, ← BitVec.ofNat_add, adjacent]

theorem conditional {base : Address} {here taken next : Fin 9} {s : Cpu}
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

theorem branch1 {base : Address} {s : Cpu} (start : Cursor base 1 s)
    (canonicalTarget : canonical (sitePC base 6) = true) :
    let dst : Fin 9 := if Cc.ne.eval s.flags then 6 else 2
    FramedReplay base s [(sitePC base 1, none)] (retire 1 s) ∧
      Cursor base dst (retire 1 s) ∧ (retire 1 s).regs = s.regs :=
  conditional start .ne 19#64 rfl (at_target base 1 6 19#64 2 (by decide))
    (at_fall base 1 2 rfl) canonicalTarget

theorem observe2 (s : Cpu) :
    observe (instructionAt 2) s = (s.rip, some (.input (s.regs.rdi + 8#64) 8)) := by
  change (s.rip, some (DataRead.input (({base := some .rdi, disp := 8} : Ea).addr s _) 8)) = _
  simp [Ea.addr, Ea.offset, Regs.get]

theorem observe3 (s : Cpu) :
    observe (instructionAt 3) s = (s.rip, some (.input (s.regs.rcx + 184#64) 8)) := by
  change (s.rip, some (DataRead.input (({base := some .rcx, disp := 184} : Ea).addr s _) 8)) = _
  simp [Ea.addr, Ea.offset, Regs.get]

theorem observe7 (s : Cpu) :
    observe (instructionAt 7) s = (s.rip, some (.input (s.regs.rsi + 136#64) 8)) := by
  change (s.rip, some (DataRead.input (({base := some .rsi, disp := 136} : Ea).addr s _) 8)) = _
  simp [Ea.addr, Ea.offset, Regs.get]

end Discv5.Model.ResultRecord.X86_64
