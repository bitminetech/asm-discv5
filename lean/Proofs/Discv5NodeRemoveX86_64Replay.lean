import Proofs.Discv5NodeRemoveX86_64
import X86.Effects

namespace Discv5.Model.NodeRemove.X86_64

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

def OutsideEvent (event : Observation) (a : Address) : Prop :=
  match event.2 with
  | some (.write p width) => ∀ i < width, a ≠ p + BitVec.ofNat 64 i
  | _ => True

def CellFrame (s t : Cpu) (event : Observation) : Prop :=
  ∀ a, OutsideEvent event a → t.mem.read a = s.mem.read a

def StackEffect (s t : Cpu) (event : Observation) : Prop :=
  match event.2 with
  | some (.returnWord a) => a = s.regs.rsp ∧ t.regs.rsp = s.regs.rsp + 8#64
  | _ => t.regs.rsp = s.regs.rsp

inductive FramedReplay (base : Address) : Cpu → List Observation → Cpu → Prop where
  | done (s : Cpu) : FramedReplay base s [] s
  | next {s t final : Cpu} {event : Observation} {tail : List Observation}
      (step : Replay base s [event] t) (frame : Preserves s t)
      (cells : CellFrame s t event) (stack : StackEffect s t event)
      (rest : FramedReplay base t tail final) : FramedReplay base s (event :: tail) final

theorem FramedReplay.trans {base : Address} {a b c : Cpu} {first second : List Observation}
    (head : FramedReplay base a first b) (tail : FramedReplay base b second c) :
    FramedReplay base a (first ++ second) c := by
  induction head with
  | done => exact tail
  | next step frame cells stack _ ih => exact .next step frame cells stack (ih tail)

theorem FramedReplay.raw {base : Address} {s t : Cpu} {trace : List Observation}
    (run : FramedReplay base s trace t) : Replay base s trace t := by
  induction run with
  | done => exact .done _
  | next step _ _ _ _ ih => exact step.trans ih

theorem FramedReplay.kept {base : Address} {s t : Cpu} {trace : List Observation}
    (run : FramedReplay base s trace t) : Preserves s t := by
  induction run with
  | done => exact rfl
  | next _ frame _ _ _ ih => exact frame.trans ih

theorem Cursor.step {base : Address} {site : Fin 31} {s : Cpu}
    (start : Cursor base site s) (frame : Preserves s (retire site s))
    (cells : CellFrame s (retire site s) (observe (instructionAt site) s))
    (stack : StackEffect s (retire site s) (observe (instructionAt site) s)) :
    FramedReplay base s [observe (instructionAt site) s] (retire site s) :=
  .next (.next site start.here start.live (fetch_instruction start.image site start.here) (.done _)) frame cells stack (.done _)

theorem Cursor.move {base : Address} {here next : Fin 31} {s : Cpu} {regs : Regs} {ip : Address}
    (start : Cursor base here s) (effect : Effect s (retire here s) regs ip)
    (destination : ip = sitePC base next) :
    Cursor base next (retire here s) :=
  ⟨effect.memory.symm ▸ start.image, effect.pc.trans destination, effect.frame.live.trans start.live⟩

theorem Cursor.forward {base : Address} {here next : Fin 31} {s : Cpu} {regs : Regs} {width : Nat}
    (start : Cursor base here s) (effect : Effect s (retire here s) regs (s.rip + BitVec.ofNat 64 width))
    (adjacent : offsets[here.val]! + width = offsets[next.val]!) :
    Cursor base next (retire here s) := by
  apply start.move effect
  rw [start.here, sitePC, sitePC, BitVec.add_assoc, ← BitVec.ofNat_add, adjacent]

theorem at_observation {base : Address} {site : Fin 31} {s : Cpu} {expected : Option Access}
    (start : Cursor base site s) (frame : Preserves s (retire site s))
    (event : observe (instructionAt site) s = (s.rip, expected))
    (cells : CellFrame s (retire site s) (s.rip, expected))
    (stack : StackEffect s (retire site s) (s.rip, expected)) :
    FramedReplay base s [(sitePC base site, expected)] (retire site s) := by
  have fetched := start.step frame (event.symm ▸ cells) (event.symm ▸ stack)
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
      Cursor base dst (retire here s) ∧ (retire here s).regs = s.regs ∧
      (retire here s).mem = s.mem := by
  have dest : s.rip + BitVec.ofNat 64 2 + delta = sitePC base taken := start.here.symm ▸ target
  have effect := branch s cc 2 delta (sitePC base taken) start.live dest canonicalTaken
  rw [← instruction] at effect
  refine ⟨at_observation start effect.frame ?_ (fun a _ => by rw [effect.memory])
    (congrArg Regs.rsp effect.registers),
    start.move effect ?_, effect.registers, effect.memory⟩
  · rw [instruction]
    rfl
  · cases decision : cc.eval s.flags
    · simp only [Bool.false_eq_true, if_false]
      exact start.here.symm ▸ fall
    · simp only [if_true]


theorem Cursor.readOrCompute {base : Address} {site next : Fin 31} {s : Cpu}
    {regs : Regs} {width : Nat} {expected : Option Access}
    (start : Cursor base site s) (effect : Effect s (retire site s) regs (s.rip + BitVec.ofNat 64 width))
    (adjacent : offsets[site.val]! + width = offsets[next.val]!)
    (event : observe (instructionAt site) s = (s.rip, expected))
    (stack : (match expected with | some (.returnWord _) => False | _ => regs.rsp = s.regs.rsp) := by rfl) :
    FramedReplay base s [(sitePC base site, expected)] (retire site s) ∧
      Cursor base next (retire site s) := by
  refine ⟨at_observation start effect.frame event (fun a _ => by rw [effect.memory]) ?_,
    start.forward effect adjacent⟩
  unfold StackEffect
  rw [effect.registers]
  cases expected with
  | none => exact stack
  | some access => cases access <;> first | exact stack | contradiction

theorem store_image {base address : Address} {m : Mem} {size : Size} {value : Val}
    (image : ImageLoaded base m)
    (disjoint : ∀ site : Fin 31, ∀ i < (instructionAt site).len, ∀ j < size.bytes,
      address + BitVec.ofNat 64 j ≠ sitePC base site + BitVec.ofNat 64 i) :
    ImageLoaded base (m.writeSize size address value) := by
  intro site
  rw [← image site]
  unfold codeBytes
  apply List.map_congr_left
  intro i inRange
  rw [List.mem_range] at inRange
  congr 1
  exact writeN_frame m address _ value size.bytes (disjoint site i inRange)

theorem Cursor.store {base address : Address} {site next : Fin 31} {s : Cpu}
    {size : Size} {value : Val} {width : Nat}
    (start : Cursor base site s)
    (effect : StoreEffect s (retire site s) (s.mem.writeSize size address value) (s.rip + BitVec.ofNat 64 width))
    (adjacent : offsets[site.val]! + width = offsets[next.val]!)
    (event : observe (instructionAt site) s = (s.rip, some (.write address size.bytes)))
    (disjoint : ∀ site : Fin 31, ∀ i < (instructionAt site).len, ∀ j < size.bytes,
      address + BitVec.ofNat 64 j ≠ sitePC base site + BitVec.ofNat 64 i) :
    FramedReplay base s [(sitePC base site, some (.write address size.bytes))] (retire site s) ∧
      Cursor base next (retire site s) := by
  refine ⟨at_observation start effect.frame event ?_ (congrArg Regs.rsp effect.registers),
    ⟨effect.written.symm ▸ store_image start.image disjoint, effect.pc.trans ?_,
      effect.frame.live.trans start.live⟩⟩
  · intro a outside
    rw [effect.written]
    exact writeN_frame s.mem address a value size.bytes (fun j h => Ne.symm (outside j h))
  · rw [start.here, sitePC, sitePC, BitVec.add_assoc, ← BitVec.ofNat_add, adjacent]

theorem branch4 {base : Address} {s : Cpu} (start : Cursor base 4 s)
    (canonicalSites : ∀ site : Fin 31, canonical (sitePC base site) = true) :
    let dst : Fin 31 := if Cc.ne.eval s.flags then 30 else 5
    FramedReplay base s [(sitePC base 4, none)] (retire 4 s) ∧
      Cursor base dst (retire 4 s) ∧ (retire 4 s).regs = s.regs ∧
      (retire 4 s).mem = s.mem :=
  conditional start .ne 97#64 rfl (at_target base 4 30 97#64 2 (by decide))
    (at_fall base 4 5 rfl) (canonicalSites 30)

theorem branch10 {base : Address} {s : Cpu} (start : Cursor base 10 s)
    (canonicalSites : ∀ site : Fin 31, canonical (sitePC base site) = true) :
    let dst : Fin 31 := if Cc.ne.eval s.flags then 20 else 11
    FramedReplay base s [(sitePC base 10, none)] (retire 10 s) ∧
      Cursor base dst (retire 10 s) ∧ (retire 10 s).regs = s.regs ∧
      (retire 10 s).mem = s.mem :=
  conditional start .ne 27#64 rfl (at_target base 10 20 27#64 2 (by decide))
    (at_fall base 10 11 rfl) (canonicalSites 20)

theorem branch13 {base : Address} {s : Cpu} (start : Cursor base 13 s)
    (canonicalSites : ∀ site : Fin 31, canonical (sitePC base site) = true) :
    let dst : Fin 31 := if Cc.ne.eval s.flags then 20 else 14
    FramedReplay base s [(sitePC base 13, none)] (retire 13 s) ∧
      Cursor base dst (retire 13 s) ∧ (retire 13 s).regs = s.regs ∧
      (retire 13 s).mem = s.mem :=
  conditional start .ne 18#64 rfl (at_target base 13 20 18#64 2 (by decide))
    (at_fall base 13 14 rfl) (canonicalSites 20)

theorem branch15 {base : Address} {s : Cpu} (start : Cursor base 15 s)
    (canonicalSites : ∀ site : Fin 31, canonical (sitePC base site) = true) :
    let dst : Fin 31 := if Cc.e.eval s.flags then 19 else 16
    FramedReplay base s [(sitePC base 15, none)] (retire 15 s) ∧
      Cursor base dst (retire 15 s) ∧ (retire 15 s).regs = s.regs ∧
      (retire 15 s).mem = s.mem :=
  conditional start .e 10#64 rfl (at_target base 15 19 10#64 2 (by decide))
    (at_fall base 15 16 rfl) (canonicalSites 19)

theorem branch18 {base : Address} {s : Cpu} (start : Cursor base 18 s)
    (canonicalSites : ∀ site : Fin 31, canonical (sitePC base site) = true) :
    let dst : Fin 31 := if Cc.b.eval s.flags then 20 else 19
    FramedReplay base s [(sitePC base 18, none)] (retire 18 s) ∧
      Cursor base dst (retire 18 s) ∧ (retire 18 s).regs = s.regs ∧
      (retire 18 s).mem = s.mem :=
  conditional start .b 3#64 rfl (at_target base 18 20 3#64 2 (by decide))
    (at_fall base 18 19 rfl) (canonicalSites 20)

theorem branch22 {base : Address} {s : Cpu} (start : Cursor base 22 s)
    (canonicalSites : ∀ site : Fin 31, canonical (sitePC base site) = true) :
    let dst : Fin 31 := if Cc.ne.eval s.flags then 9 else 23
    FramedReplay base s [(sitePC base 22, none)] (retire 22 s) ∧
      Cursor base dst (retire 22 s) ∧ (retire 22 s).regs = s.regs ∧
      (retire 22 s).mem = s.mem :=
  conditional start .ne (-46#64) rfl (at_target base 22 9 (-46#64) 2 (by decide))
    (at_fall base 22 23 rfl) (canonicalSites 9)

theorem branch24 {base : Address} {s : Cpu} (start : Cursor base 24 s)
    (canonicalSites : ∀ site : Fin 31, canonical (sitePC base site) = true) :
    let dst : Fin 31 := if Cc.e.eval s.flags then 30 else 25
    FramedReplay base s [(sitePC base 24, none)] (retire 24 s) ∧
      Cursor base dst (retire 24 s) ∧ (retire 24 s).regs = s.regs ∧
      (retire 24 s).mem = s.mem :=
  conditional start .e 26#64 rfl (at_target base 24 30 26#64 2 (by decide))
    (at_fall base 24 25 rfl) (canonicalSites 30)

def noAccess (base : Address) (sites : List (Fin 31)) : List Observation :=
  sites.map (fun site => (sitePC base site, none))

theorem observe0 (s : Cpu) :
    observe (instructionAt 0) s = (s.rip, some (.read (s.regs.rsi + 104#64) 1)) := by
  change (s.rip, some (Access.read (({base := some .rsi, disp := 104} : Ea).addr s _) 1)) = _
  simp [Ea.addr, Ea.offset, Regs.get]

theorem observe1 (s : Cpu) :
    observe (instructionAt 1) s = (s.rip, some (.read (s.regs.rsi + 105#64) 1)) := by
  change (s.rip, some (Access.read (({base := some .rsi, disp := 105} : Ea).addr s _) 1)) = _
  simp [Ea.addr, Ea.offset, Regs.get]

theorem observe2 (s : Cpu) :
    observe (instructionAt 2) s = (s.rip, some (.write (s.regs.rsi + 104#64) 1)) := by
  change (s.rip, some (Access.write (({base := some .rsi, disp := 104} : Ea).addr s _) 1)) = _
  simp [Ea.addr, Ea.offset, Regs.get]

theorem observe5 (s : Cpu) :
    observe (instructionAt 5) s = (s.rip, some (.read (s.regs.rdi + 8#64) 8)) := by
  change (s.rip, some (Access.read (({base := some .rdi, disp := 8} : Ea).addr s _) 8)) = _
  simp [Ea.addr, Ea.offset, Regs.get]

theorem observe9 (s : Cpu) :
    observe (instructionAt 9) s = (s.rip, some (.read (s.regs.r8 + 104#64) 1)) := by
  change (s.rip, some (Access.read (({base := some .r8, disp := 104} : Ea).addr s _) 1)) = _
  simp [Ea.addr, Ea.offset, Regs.get]

theorem observe11 (s : Cpu) :
    observe (instructionAt 11) s = (s.rip, some (.read (s.regs.r8 + 105#64) 1)) := by
  change (s.rip, some (Access.read (({base := some .r8, disp := 105} : Ea).addr s _) 1)) = _
  simp [Ea.addr, Ea.offset, Regs.get]

theorem observe16 (s : Cpu) :
    observe (instructionAt 16) s = (s.rip, some (.read (s.regs.r8 + 120#64) 8)) := by
  change (s.rip, some (Access.read (({base := some .r8, disp := 120} : Ea).addr s _) 8)) = _
  simp [Ea.addr, Ea.offset, Regs.get]

theorem observe17 (s : Cpu) :
    observe (instructionAt 17) s = (s.rip, some (.read (s.regs.r10 + 120#64) 8)) := by
  change (s.rip, some (Access.read (({base := some .r10, disp := 120} : Ea).addr s _) 8)) = _
  simp [Ea.addr, Ea.offset, Regs.get]

theorem observe25 (s : Cpu) :
    observe (instructionAt 25) s = (s.rip, some (.write (s.regs.r10 + 104#64) 1)) := by
  change (s.rip, some (Access.write (({base := some .r10, disp := 104} : Ea).addr s _) 1)) = _
  simp [Ea.addr, Ea.offset, Regs.get]

theorem observe26 (s : Cpu) :
    observe (instructionAt 26) s = (s.rip, some (.write (s.regs.r10 + 106#64) 1)) := by
  change (s.rip, some (Access.write (({base := some .r10, disp := 106} : Ea).addr s _) 1)) = _
  simp [Ea.addr, Ea.offset, Regs.get]

theorem observe27 (s : Cpu) :
    observe (instructionAt 27) s = (s.rip, some (.write (s.regs.r10 + 107#64) 1)) := by
  change (s.rip, some (Access.write (({base := some .r10, disp := 107} : Ea).addr s _) 1)) = _
  simp [Ea.addr, Ea.offset, Regs.get]

theorem observe28 (s : Cpu) :
    observe (instructionAt 28) s = (s.rip, some (.read (s.regs.rdi + 24#64) 8)) := by
  change (s.rip, some (Access.read (({base := some .rdi, disp := 24} : Ea).addr s _) 8)) = _
  simp [Ea.addr, Ea.offset, Regs.get]

theorem observe29 (s : Cpu) :
    observe (instructionAt 29) s = (s.rip, some (.write (s.regs.r10 + 128#64) 8)) := by
  change (s.rip, some (Access.write (({base := some .r10, disp := 128} : Ea).addr s _) 8)) = _
  simp [Ea.addr, Ea.offset, Regs.get]


end Discv5.Model.NodeRemove.X86_64
