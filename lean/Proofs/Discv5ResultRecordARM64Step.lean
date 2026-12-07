import Proofs.Discv5ResultRecordARM64

namespace Discv5.Model.ResultRecord.ARM64

open Arm64 Discv5.Baseline
open Discv5.Model.Closer.ARM64 (add_exact)

inductive FramedReplay (base : Address) : State → List Observation → State → Prop where
  | done (s : State) : FramedReplay base s [] s
  | next {s t final : State} {event : Observation} {tail : List Observation}
      (step : Replay base s [event] t) (frame : Preserves s t)
      (rest : FramedReplay base t tail final) : FramedReplay base s (event :: tail) final

theorem FramedReplay.trans {base : Address} {a b c : State} {first second : List Observation}
    (head : FramedReplay base a first b) (tail : FramedReplay base b second c) :
    FramedReplay base a (first ++ second) c := by
  induction head with
  | done => exact tail
  | next step frame _ ih => exact .next step frame (ih tail)

theorem FramedReplay.raw {base : Address} {s t : State} {trace : List Observation}
    (run : FramedReplay base s trace t) : Replay base s trace t := by
  induction run with
  | done => exact .done _
  | next step _ _ ih => exact step.trans ih

theorem FramedReplay.kept {base : Address} {s t : State} {trace : List Observation}
    (run : FramedReplay base s trace t) : Preserves s t := by
  induction run with
  | done => exact .refl _
  | next _ frame _ ih => exact frame.trans ih

structure Cursor (base : Address) (site : Fin 8) (s : State) : Prop where
  loaded : ImageLoaded base s.mem
  here : s.pc = sitePC base site
  live : s.status = .Running

theorem Cursor.step {base : Address} {s t : State} {site : Fin 8} {event : Observation}
    (start : Cursor base site s)
    (effect : (program base).evalInst instructions[site.val]! s = t)
    (obs : observe instructions[site.val]! s = event) (frame : Preserves s t) :
    FramedReplay base s [event] t := by
  have step := replay_at site start.loaded start.live start.here effect
  rw [obs] at step
  exact .next step frame (.done _)

theorem Cursor.next {base : Address} {s t : State} {a b : Fin 8}
    (start : Cursor base a s) (frame : Preserves s t) (here : t.pc = sitePC base b) :
    Cursor base b t :=
  ⟨frame.memory.symm ▸ start.loaded, here, frame.live.trans start.live⟩

theorem write_same (s : State) (reg : BitVec 5) (value pc : Address)
    (stored : reg ≠ 31#5) :
    (writeAt s reg value pc).readReg64 (.gpr reg) = value := by
  simp [writeAt, State.setPC, State.readReg64, State.writeReg64, RegFile.read, RegFile.write, stored]

theorem write_other (s : State) (reg other : BitVec 5) (value pc : Address)
    (distinct : other ≠ reg) :
    (writeAt s reg value pc).readReg64 (.gpr other) = s.readReg64 (.gpr other) := by
  by_cases stored : reg = 31#5 <;>
    simp [writeAt, State.setPC, State.readReg64, State.writeReg64, RegFile.read, RegFile.write,
      distinct, stored]

theorem eval_load64 (s : State) (dst src : BitVec 5) (off : Address)
    (dstOK : dst ≠ 31#5) (readable : s.mem.canRead (s.readReg64 (.gpr src) + off) 8 = true) :
    execInstWithSvc noSyscalls (.ldr .W64 .X64 false (.gpr dst) (.Offset (.gpr src) off)) s =
      writeAt s dst (s.mem.read64 (s.readReg64 (.gpr src) + off)) (s.pc + 4#64) := by
  simp [execInstWithSvc, evalAddrMode, checkAddrSPAligned, checkRegSPAligned, AddrMode.baseReg,
    MemWidth.bytes, Memory.readSized, State.writeReg, State.writeReg64,
    State.advancePC, State.setPC, writeAt, readable, dstOK]

theorem site_add (base : Address) (a b : Fin 8) (offset : Address)
    (distance : BitVec.ofNat 64 (4 * a.val) + offset = BitVec.ofNat 64 (4 * b.val)) :
    sitePC base a + offset = sitePC base b := by
  simpa only [sitePC, BitVec.add_assoc] using congrArg (base + ·) distance

theorem Cursor.write {base : Address} {s : State} {a b : Fin 8}
    (start : Cursor base a s) (dst : BitVec 5) (value : Address) (read : Option (Address × Nat))
    (allowed : clobbered dst)
    (effect : (program base).evalInst instructions[a.val]! s =
      writeAt s dst value (sitePC base b))
    (event : observe instructions[a.val]! s = (sitePC base a, read)) :
    let t := writeAt s dst value (sitePC base b)
    FramedReplay base s [(sitePC base a, read)] t ∧ Cursor base b t :=
  ⟨start.step effect event (preserves_write s dst value _ allowed),
    start.next (preserves_write s dst value _ allowed) rfl⟩

theorem Cursor.branch {base : Address} {s : State} {a b : Fin 8}
    (start : Cursor base a s)
    (effect : (program base).evalInst instructions[a.val]! s = s.setPC (sitePC base b))
    (event : observe instructions[a.val]! s = (sitePC base a, none)) :
    let t := s.setPC (sitePC base b)
    FramedReplay base s [(sitePC base a, none)] t ∧ Cursor base b t :=
  ⟨start.step effect event (preserves_pc s _), start.next (preserves_pc s _) rfl⟩

theorem eval_add (s : State) (dst src : BitVec 5) (value : BitVec 12) (dstOK : dst ≠ 31#5) :
    execInstWithSvc noSyscalls (add dst src value) s =
      writeAt s dst (s.readReg64 (.gpr src) + value.zeroExtend 64) (s.pc + 4#64) := by
  have sum := add_exact (s.readReg64 (.gpr src)) (value.zeroExtend 64)
  change (s.writeReg64 (.gpr dst)
      (evalAddSub .W64 .ADD (s.readReg64 (.gpr src)) (value.zeroExtend 64) none).1).advancePC = _
  rw [sum]
  simp [State.writeReg64, State.advancePC, State.setPC, writeAt, dstOK]

theorem site1 {base : Address} {s : State} (start : Cursor base 1 s)
    (allowed : s.mem.canRead (s.readReg64 (.gpr 0) + 8#64) 8 = true) :
    let t := writeAt s 9 (s.mem.read64 (s.readReg64 (.gpr 0) + 8#64)) (sitePC base 2)
    FramedReplay base s [(sitePC base 1, some (s.readReg64 (.gpr 0) + 8#64, 8))] t ∧ Cursor base 2 t := by
  apply start.write 9 _ _ (by unfold clobbered; decide)
  · change execInstWithSvc noSyscalls (.ldr .W64 .X64 false (.gpr 9) (.Offset (.gpr 0) 8)) s = _
    rw [eval_load64 s 9 0 8 (by decide) allowed, start.here]
    exact congrArg (fun pc : Address => writeAt s _ _ pc) (site_add base 1 2 4 (by decide))
  · change (s.pc, some (s.readReg64 (.gpr 0) + 8#64, 8)) = _
    rw [start.here]

theorem site2 {base : Address} {s : State} (start : Cursor base 2 s)
    (allowed : s.mem.canRead (s.readReg64 (.gpr 9) + 184#64) 8 = true) :
    let t := writeAt s 1 (s.mem.read64 (s.readReg64 (.gpr 9) + 184#64)) (sitePC base 3)
    FramedReplay base s [(sitePC base 2, some (s.readReg64 (.gpr 9) + 184#64, 8))] t ∧ Cursor base 3 t := by
  apply start.write 1 _ _ (by unfold clobbered; decide)
  · change execInstWithSvc noSyscalls (.ldr .W64 .X64 false (.gpr 1) (.Offset (.gpr 9) 184)) s = _
    rw [eval_load64 s 1 9 184 (by decide) allowed, start.here]
    exact congrArg (fun pc : Address => writeAt s _ _ pc) (site_add base 2 3 4 (by decide))
  · change (s.pc, some (s.readReg64 (.gpr 9) + 184#64, 8)) = _
    rw [start.here]

theorem site3 {base : Address} {s : State} (start : Cursor base 3 s) :
    let t := writeAt s 0 (s.readReg64 (.gpr 9) + 192#64) (sitePC base 4)
    FramedReplay base s [(sitePC base 3, none)] t ∧ Cursor base 4 t := by
  apply start.write 0 _ _ (by unfold clobbered; decide)
  · change execInstWithSvc noSyscalls (add 0 9 192) s = _
    rw [eval_add s 0 9 192 (by decide), start.here]
    exact congrArg (fun pc : Address => writeAt s _ _ pc) (site_add base 3 4 4 (by decide))
  · change (s.pc, none) = _
    rw [start.here]

theorem site5 {base : Address} {s : State} (start : Cursor base 5 s) :
    let t := writeAt s 0 (s.readReg64 (.gpr 1) + 144#64) (sitePC base 6)
    FramedReplay base s [(sitePC base 5, none)] t ∧ Cursor base 6 t := by
  apply start.write 0 _ _ (by unfold clobbered; decide)
  · change execInstWithSvc noSyscalls (add 0 1 144) s = _
    rw [eval_add s 0 1 144 (by decide), start.here]
    exact congrArg (fun pc : Address => writeAt s _ _ pc) (site_add base 5 6 4 (by decide))
  · change (s.pc, none) = _
    rw [start.here]

theorem site6 {base : Address} {s : State} (start : Cursor base 6 s)
    (allowed : s.mem.canRead (s.readReg64 (.gpr 1) + 136#64) 8 = true) :
    let t := writeAt s 1 (s.mem.read64 (s.readReg64 (.gpr 1) + 136#64)) (sitePC base 7)
    FramedReplay base s [(sitePC base 6, some (s.readReg64 (.gpr 1) + 136#64, 8))] t ∧ Cursor base 7 t := by
  apply start.write 1 _ _ (by unfold clobbered; decide)
  · change execInstWithSvc noSyscalls (.ldr .W64 .X64 false (.gpr 1) (.Offset (.gpr 1) 136)) s = _
    rw [eval_load64 s 1 1 136 (by decide) allowed, start.here]
    exact congrArg (fun pc : Address => writeAt s _ _ pc) (site_add base 6 7 4 (by decide))
  · change (s.pc, some (s.readReg64 (.gpr 1) + 136#64, 8)) = _
    rw [start.here]

theorem site0 {base : Address} {s : State} (start : Cursor base 0 s) :
    let target : Fin 8 := if s.readReg64 (.gpr 1) = 0#64 then 1 else 5
    let t := s.setPC (sitePC base target)
    FramedReplay base s [(sitePC base 0, none)] t ∧ Cursor base target t := by
  dsimp only
  apply start.branch
  · change (if ((s.readReg64 (.gpr 1) == 0) != true) then s.setPC (s.pc + 20#64)
      else s.setPC (s.pc + 4#64)) = _
    rw [start.here, site_add base 0 5 20#64 (by decide), site_add base 0 1 4#64 (by decide)]
    simp
    split <;> rfl
  · change (s.pc, none) = _
    rw [start.here]

theorem site4 {base : Address} {s : State} (start : Cursor base 4 s) :
    FramedReplay base s [(sitePC base 4, none)] (s.setPC (s.readReg64 (.gpr 30))) := by
  refine start.step rfl ?_ (preserves_pc s _)
  change (s.pc, none) = _
  rw [start.here]

theorem site7 {base : Address} {s : State} (start : Cursor base 7 s) :
    FramedReplay base s [(sitePC base 7, none)] (s.setPC (s.readReg64 (.gpr 30))) := by
  refine start.step rfl ?_ (preserves_pc s _)
  change (s.pc, none) = _
  rw [start.here]

theorem pc_read (s : State) (pc : Address) (reg : BitVec 5) :
    (s.setPC pc).readReg64 (.gpr reg) = s.readReg64 (.gpr reg) := rfl

theorem write_read (s : State) (dst reg : BitVec 5) (value pc : Address)
    (stored : dst ≠ 31#5) :
    (writeAt s dst value pc).readReg64 (.gpr reg) =
      if reg = dst then value else s.readReg64 (.gpr reg) := by
  by_cases same : reg = dst
  · subst reg
    simpa using write_same s dst value pc stored
  · simpa only [if_neg same] using write_other s dst reg value pc same

theorem write_mem (s : State) (reg : BitVec 5) (value pc : Address) :
    (writeAt s reg value pc).mem = s.mem := by
  by_cases h : reg = 31#5 <;> simp [writeAt, State.writeReg64, State.setPC, h]

end Discv5.Model.ResultRecord.ARM64
