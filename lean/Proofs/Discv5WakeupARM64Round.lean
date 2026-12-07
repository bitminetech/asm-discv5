import Proofs.Discv5WakeupARM64Deadline

namespace Discv5.Wakeup.ARM64

open Arm64 Discv5.Baseline
open Discv5.Action.ARM64 (sitePC site_advance writeAt compare_gpr load_gpr)
open Discv5.Model.Closer.ARM64 (compareFlags)
open Discv5.Model.NodeCount.ARM64 (eval_add eval_load8 write_same write_other)
open Discv5.Bucket.ARM64 (Access)

structure ContextPreserved (s t : State) : Prop where
  live : t.status = s.status
  stack : t.sp = s.sp
  thread : t.tpidrEl0 = s.tpidrEl0
  symbols : t.symtab = s.symtab

theorem ContextPreserved.trans {s t u : State}
    (first : ContextPreserved s t) (second : ContextPreserved t u) : ContextPreserved s u :=
  ⟨second.live.trans first.live, second.stack.trans first.stack, second.thread.trans first.thread, second.symbols.trans first.symbols⟩

inductive Replay (base stop : Address) : State → List Access → State → Prop where
  | done (s : State) : Replay base stop s [] s
  | next {s t : State} (i : Site) {trace : List Access}
      (live : s.status = .Running) (inside : s.pc ≠ stop)
      (pc : s.pc = sitePC base i)
      (fetched : (program base).fetchMem s.mem s.pc = some instructions[i.val]!)
      (rest : Replay base stop ((program base).evalInst instructions[i.val]! s) trace t) :
      Replay base stop s (observe s instructions[i.val]! :: trace) t

theorem Replay.append {base stop : Address} {s m t : State} {head tail : List Access}
    (first : Replay base stop s head m) (rest : Replay base stop m tail t) :
    Replay base stop s (head ++ tail) t := by
  induction first with
  | done => exact rest
  | next index live inside pc fetched _ ih => exact .next index live inside pc fetched (ih rest)

structure Cursor (base stop : Address) (i : Site) (s : State) : Prop where
  loaded : ImageLoaded base s.mem
  live : s.status = .Running
  here : s.pc = sitePC base i
  internal : ∀ i : Site, sitePC base i ≠ stop

theorem Cursor.step {base stop : Address} {i : Site} {s t : State} (start : Cursor base stop i s)
    {event : Access} (effect : (program base).evalInst instructions[i.val]! s = t)
    (obs : observe s instructions[i.val]! = event) :
    Replay base stop s [event] t := by
  rw [← effect, ← obs]
  exact .next i start.live (start.here ▸ start.internal i) start.here
    (by rw [start.here]; exact fetch_image start.loaded i) (.done _)

theorem Cursor.advance {base stop : Address} {i j : Site} {s t : State}
    (start : Cursor base stop i s) (memory : t.mem = s.mem) (live : t.status = s.status)
    (pc : t.pc = sitePC base j) : Cursor base stop j t :=
  ⟨memory ▸ start.loaded, live.trans start.live, pc, start.internal⟩

def slot (s : State) : Address := s.readReg64 (.gpr 10)
def marker (s : State) : BitVec 8 := s.mem.read8 (slot s + 124)
def deadline (s : State) : Address := s.mem.read64 (slot s + 128)
def counter (s : State) : Address := s.readReg64 (.gpr 11)

def blockTrace (base : Address) (s : State) : List Access :=
  [⟨sitePC base 20, some (slot s + 124, 1), none⟩, ⟨sitePC base 21, none, none⟩] ++
  (if marker s = 0#8 then []
   else [⟨sitePC base 22, some (slot s + 128, 8), none⟩,
         ⟨sitePC base 23, none, none⟩, ⟨sitePC base 24, none, none⟩]) ++
  [⟨sitePC base 25, none, none⟩, ⟨sitePC base 26, none, none⟩, ⟨sitePC base 27, none, none⟩]

theorem load_marker {base stop : Address} {s : State} (cursor : Cursor base stop 20 s)
    (grant : s.mem.canRead (slot s + 124) 1 = true) :
    let t := writeAt s 9 ((marker s).zeroExtend 64) (sitePC base 21)
    Replay base stop s [⟨sitePC base 20, some (slot s + 124, 1), none⟩] t ∧
      Cursor base stop 21 t := by
  have hs : (program base).evalInst instructions[20]! s =
      writeAt s 9 ((marker s).zeroExtend 64) (sitePC base 21) := by
    change execInstWithSvc noSyscalls
      (.ldr .W32 .B8 false (.gpr 9) (.Offset (.gpr 10) 124)) s = _
    rw [eval_load8 s 9 10 124 (by decide) grant, cursor.here, site_advance]
    rfl
  refine ⟨cursor.step hs ?_, cursor.advance rfl rfl rfl⟩
  change (⟨s.pc, some (slot s + 124, 1), none⟩ : Access) = _
  rw [cursor.here]
  rfl

theorem branch_marker {base stop : Address} {s : State} (cursor : Cursor base stop 21 s)
    (byte : BitVec 8) (inReg : s.readReg64 (.gpr 9) = byte.zeroExtend 64) :
    let next : Site := if byte = 0#8 then 25 else 22
    let t := s.setPC (sitePC base next)
    Replay base stop s [⟨sitePC base 21, none, none⟩] t ∧ Cursor base stop next t := by
  have width : s.readReg .W32 (.gpr 9) = byte.zeroExtend 64 := by
    unfold State.readReg State.readReg32
    rw [inReg]
    apply BitVec.eq_of_toNat_eq
    simp [BitVec.toNat_setWidth]
  have hzero : byte.zeroExtend 64 = 0#64 ↔ byte = 0#8 := by
    rw [← BitVec.toNat_inj, ← BitVec.toNat_inj (x := byte)]
    have bound : byte.toNat < 2^64 := by have := byte.isLt; omega
    simp [Nat.mod_eq_of_lt bound]
  have distance : sitePC base 21 + 16#64 = sitePC base 25 := by
    rw [sitePC, BitVec.add_assoc]
    rfl
  let next : Site := if byte = 0#8 then 25 else 22
  have hs : (program base).evalInst instructions[21]! s = s.setPC (sitePC base next) := by
    change (if s.readReg .W32 (.gpr 9) == 0#64 then s.setPC (s.pc + 16#64)
      else s.advancePC) = _
    rw [width]
    simp only [beq_iff_eq, hzero, cursor.here]
    by_cases zero : byte = 0#8
    · have following : next = 25 := if_pos zero
      rw [if_pos zero, following]
      exact congrArg s.setPC distance
    · have following : next = 22 := if_neg zero
      rw [if_neg zero, following]
      change s.setPC (s.pc + 4#64) = s.setPC (sitePC base 22)
      rw [cursor.here]
      exact congrArg s.setPC (site_advance base 21)
  refine ⟨cursor.step hs ?_, cursor.advance rfl rfl rfl⟩
  change (⟨s.pc, none, none⟩ : Access) = _
  rw [cursor.here]
  rfl

def activeSlotTrace (base address : Address) : List Access :=
  [⟨sitePC base 22, some (address + 128, 8), none⟩,
   ⟨sitePC base 23, none, none⟩, ⟨sitePC base 24, none, none⟩]

def selectedSlot (base : Address) (s : State) : State :=
  let loaded := writeAt s 9 (deadline s) (sitePC base 23)
  let compared := (loaded.setPState (compareFlags (deadline s) (s.readReg64 (.gpr 20)))).setPC (sitePC base 24)
  writeAt compared 20 (selectEarlier (deadline s) (s.readReg64 (.gpr 20))) (sitePC base 25)

theorem select_active_slot {base stop : Address} {s : State} (cursor : Cursor base stop 22 s)
    (grant : s.mem.canRead (slot s + 128) 8 = true) :
    Replay base stop s (activeSlotTrace base (slot s)) (selectedSlot base s) ∧
      Cursor base stop 25 (selectedSlot base s) := by
  let loaded := writeAt s 9 (deadline s) (sitePC base 23)
  let compared := (loaded.setPState (compareFlags (deadline s) (s.readReg64 (.gpr 20)))).setPC (sitePC base 24)
  have load : (program base).evalInst instructions[22]! s = loaded := by
    change (Discv5.Action.ARM64.program base).evalInst (.ldr .W64 .X64 false (.gpr 9) (.Offset (.gpr 10) 128)) s = _
    rw [load_gpr base s 9 10 128 grant]
    change (s.writeReg64 (.gpr 9) (deadline s)).setPC (s.pc + 4#64) = loaded
    rw [cursor.here, site_advance]
    rfl
  have loadedCursor : Cursor base stop 23 loaded := cursor.advance rfl rfl rfl
  have r9 : loaded.readReg64 (.gpr 9) = deadline s := write_same _ _ _ _ (by decide)
  have r20 : loaded.readReg64 (.gpr 20) = s.readReg64 (.gpr 20) := write_other _ _ _ _ _ (by decide)
  have compare : (program base).evalInst instructions[23]! loaded = compared := by
    change (Discv5.Action.ARM64.program base).evalInst (.addSubShift .W64 .SUBS .xzr (.gpr 9) (.gpr 20) .LSL 0) loaded = _
    rw [compare_gpr, r9, r20]
    change (loaded.setPState _).setPC (loaded.pc + 4#64) = compared
    rw [loadedCursor.here, site_advance]
    rfl
  have comparedCursor : Cursor base stop 24 compared := loadedCursor.advance rfl rfl rfl
  have flags : compared.pstate = compareFlags (compared.readReg64 temporaryReg) (compared.readReg64 deadlineReg) := by
    change compareFlags (deadline s) (s.readReg64 (.gpr 20)) =
      compareFlags (loaded.readReg64 (.gpr 9)) (loaded.readReg64 (.gpr 20))
    rw [r9, r20]
  have select : (program base).evalInst instructions[24]! compared = selectedSlot base s := by
    change (program base).evalInst (.condSelect .W64 .CSEL deadlineReg temporaryReg deadlineReg .CC) compared = _
    rw [eval_select_earlier base compared flags]
    have left : compared.readReg64 temporaryReg = deadline s := r9
    have right : compared.readReg64 deadlineReg = s.readReg64 (.gpr 20) := r20
    rw [left, right]
    change (compared.writeReg64 deadlineReg _).setPC (compared.pc + 4#64) = _
    rw [comparedCursor.here, site_advance]
    rfl
  have a := cursor.step load (event := ⟨sitePC base 22, some (slot s + 128, 8), none⟩)
    (by change (⟨s.pc, some (slot s + 128, 8), none⟩ : Access) = _; rw [cursor.here]; rfl)
  have b := loadedCursor.step compare (event := ⟨sitePC base 23, none, none⟩)
    (by change (⟨loaded.pc, none, none⟩ : Access) = _; rw [loadedCursor.here]; rfl)
  have c := comparedCursor.step select (event := ⟨sitePC base 24, none, none⟩)
    (by change (⟨compared.pc, none, none⟩ : Access) = _; rw [comparedCursor.here]; rfl)
  exact ⟨a.append (b.append c), comparedCursor.advance rfl rfl rfl⟩

def nextSlot (base : Address) (s : State) : State :=
  writeAt s 10 (slot s + 152) (sitePC base 26)

def decremented (base : Address) (s : State) : State :=
  let advanced := nextSlot base s
  ((advanced.writeReg64 (.gpr 11) (counter s - 1)).setPState
    (compareFlags (counter s) 1)).setPC (sitePC base 27)

def roundNext (s : State) : Site := if counter s = 1#64 then 28 else 20

def afterRound (base : Address) (s : State) : State :=
  (decremented base s).setPC (sitePC base (roundNext s))

def advanceSlotTrace (base : Address) : List Access :=
  [⟨sitePC base 25, none, none⟩, ⟨sitePC base 26, none, none⟩, ⟨sitePC base 27, none, none⟩]

theorem advance_slot {base stop : Address} {s : State} (cursor : Cursor base stop 25 s) :
    Replay base stop s (advanceSlotTrace base) (afterRound base s) ∧
      Cursor base stop (roundNext s) (afterRound base s) := by
  have step1 : (program base).evalInst instructions[25]! s = nextSlot base s := by
    change execInstWithSvc noSyscalls (Discv5.Model.NodeCount.ARM64.add 10 10 152) s = _
    rw [eval_add s 10 10 152 (by decide), cursor.here, site_advance]
    rfl
  have at26 : Cursor base stop 26 (nextSlot base s) := cursor.advance rfl rfl rfl
  have preserveCount : counter (nextSlot base s) = counter s :=
    write_other _ _ _ _ _ (by decide)
  have step2 : (program base).evalInst instructions[26]! (nextSlot base s) = decremented base s := by
    change (program base).evalInst (.addSubImm .W64 .SUBS (.gpr 11) (.gpr 11) 1 false) (nextSlot base s) = _
    rw [eval_decrement]
    change (((nextSlot base s).writeReg64 (.gpr 11) (counter (nextSlot base s) - 1)).setPState
      (compareFlags (counter (nextSlot base s)) 1)).setPC ((nextSlot base s).pc + 4#64) = _
    rw [preserveCount, at26.here, site_advance]
    rfl
  have at27 : Cursor base stop 27 (decremented base s) := at26.advance rfl rfl rfl
  have step3 : (program base).evalInst instructions[27]! (decremented base s) = afterRound base s := by
    change (program base).evalInst (.bCond .NE (-28)) (decremented base s) = _
    rw [eval_branch_nonzero base _ (-28) (counter s) (1#64) rfl]
    have back : sitePC base 27 + (-28#64) = sitePC base 20 := by
      rw [sitePC, BitVec.add_assoc]
      rfl
    by_cases done : counter s = 1#64
    · simp only [done, if_pos, afterRound, roundNext]
      change (decremented base s).setPC ((decremented base s).pc + 4#64) = _
      rw [at27.here, site_advance]
      rfl
    · simp only [done, if_false, afterRound, roundNext, at27.here]
      exact congrArg (decremented base s).setPC back
  have a := cursor.step step1 (event := ⟨sitePC base 25, none, none⟩)
    (by change (⟨s.pc, none, none⟩ : Access) = _; rw [cursor.here]; rfl)
  have b := at26.step step2 (event := ⟨sitePC base 26, none, none⟩)
    (by change (⟨(nextSlot base s).pc, none, none⟩ : Access) = _; rfl)
  have c := at27.step step3 (event := ⟨sitePC base 27, none, none⟩)
    (by change (⟨(decremented base s).pc, none, none⟩ : Access) = _; rfl)
  exact ⟨a.append (b.append c), at27.advance rfl rfl rfl⟩

theorem one_round {base stop : Address} {s : State} (cursor : Cursor base stop 20 s)
    (flag : s.mem.canRead (slot s + 124) 1 = true)
    (time : marker s ≠ 0#8 → s.mem.canRead (slot s + 128) 8 = true) :
    ∃ t, Replay base stop s (blockTrace base s) t ∧ Cursor base stop (roundNext s) t ∧
      t.mem = s.mem ∧ slot t = slot s + 152 ∧ counter t = counter s - 1 ∧
      t.readReg64 (.gpr 28) = s.readReg64 (.gpr 28) ∧
      t.readReg64 (.gpr 20) =
        (if marker s = 0#8 then s.readReg64 (.gpr 20) else selectEarlier (deadline s) (s.readReg64 (.gpr 20))) ∧
      ContextPreserved s t := by
  let a := writeAt s 9 ((marker s).zeroExtend 64) (sitePC base 21)
  have a9 : a.readReg64 (.gpr 9) = (marker s).zeroExtend 64 := write_same _ _ _ _ (by decide)
  obtain ⟨first, ca⟩ := load_marker cursor flag
  obtain ⟨second, cb⟩ := branch_marker ca (marker s) a9
  let following : Site := if marker s = 0#8 then 25 else 22
  let b := a.setPC (sitePC base following)
  change Replay base stop a [⟨sitePC base 21, none, none⟩] b at second
  change Cursor base stop following b at cb
  have keepB (r : BitVec 5) (fixed : r ≠ 9#5) :
      b.readReg64 (.gpr r) = s.readReg64 (.gpr r) := by
    change a.readReg64 (.gpr r) = _
    exact write_other _ _ _ _ _ fixed
  have bSlot : slot b = slot s := keepB 10 (by decide)
  have bCount : counter b = counter s := keepB 11 (by decide)
  have bArg : b.readReg64 (.gpr 28) = s.readReg64 (.gpr 28) := keepB 28 (by decide)
  have bTime : b.readReg64 (.gpr 20) = s.readReg64 (.gpr 20) := keepB 20 (by decide)
  have finish (u : State) (start : Cursor base stop 25 u)
      (memory : u.mem = s.mem) (pointer : slot u = slot s) (remaining : counter u = counter s)
      (arg : u.readReg64 (.gpr 28) = s.readReg64 (.gpr 28))
      (chosen : u.readReg64 (.gpr 20) =
        (if marker s = 0#8 then s.readReg64 (.gpr 20) else selectEarlier (deadline s) (s.readReg64 (.gpr 20)))) :
      Replay base stop u (advanceSlotTrace base) (afterRound base u) ∧
        Cursor base stop (roundNext s) (afterRound base u) ∧
        (afterRound base u).mem = s.mem ∧ slot (afterRound base u) = slot s + 152 ∧
        counter (afterRound base u) = counter s - 1 ∧
        (afterRound base u).readReg64 (.gpr 28) = s.readReg64 (.gpr 28) ∧
        (afterRound base u).readReg64 (.gpr 20) =
          (if marker s = 0#8 then s.readReg64 (.gpr 20) else selectEarlier (deadline s) (s.readReg64 (.gpr 20))) := by
    obtain ⟨run, next⟩ := advance_slot start
    refine ⟨run, by simpa only [roundNext, remaining] using next, memory, ?_, ?_, ?_, ?_⟩
    · have keep := write_other (nextSlot base u) 11 10 (counter u - 1) (sitePC base 27) (by decide)
      change (Discv5.Model.NodeCount.ARM64.writeAt (nextSlot base u) 11 (counter u - 1) (sitePC base 27)).readReg64 (.gpr 10) = _
      rw [keep]
      exact (write_same _ _ _ _ (by decide)).trans (congrArg (· + 152) pointer)
    · change (Discv5.Model.NodeCount.ARM64.writeAt (nextSlot base u) 11 (counter u - 1) (sitePC base 27)).readReg64 (.gpr 11) = _
      exact (write_same _ _ _ _ (by decide)).trans (congrArg (· - 1) remaining)
    · change (Discv5.Model.NodeCount.ARM64.writeAt (nextSlot base u) 11 (counter u - 1) (sitePC base 27)).readReg64 (.gpr 28) = _
      exact (write_other _ _ _ _ _ (by decide)).trans ((write_other _ _ _ _ _ (by decide)).trans arg)
    · change (Discv5.Model.NodeCount.ARM64.writeAt (nextSlot base u) 11 (counter u - 1) (sitePC base 27)).readReg64 (.gpr 20) = _
      exact (write_other _ _ _ _ _ (by decide)).trans ((write_other _ _ _ _ _ (by decide)).trans chosen)
  by_cases empty : marker s = 0#8
  · have c25 : Cursor base stop 25 b := by have next : following = 25 := if_pos empty; exact next ▸ cb
    obtain ⟨run, rest⟩ := finish b c25 rfl bSlot bCount bArg (by simpa [empty] using bTime)
    exact ⟨_, by simpa [blockTrace, empty, advanceSlotTrace] using first.append (second.append run), rest.1, rest.2.1, rest.2.2.1, rest.2.2.2.1, rest.2.2.2.2.1, rest.2.2.2.2.2, ⟨rfl,rfl,rfl,rfl⟩⟩
  · have c22 : Cursor base stop 22 b := by have next : following = 22 := if_neg empty; exact next ▸ cb
    have grant : b.mem.canRead (slot b + 128) 8 = true := by
      rw [show b.mem = s.mem from rfl, bSlot]
      exact time empty
    obtain ⟨runActive, c25⟩ := select_active_slot c22 grant
    have bDeadline : deadline b = deadline s := by
      unfold deadline
      rw [show b.mem = s.mem from rfl, bSlot]
    let u := selectedSlot base b
    let loaded := writeAt b 9 (deadline b) (sitePC base 23)
    let compared := (loaded.setPState (compareFlags (deadline b) (b.readReg64 (.gpr 20)))).setPC (sitePC base 24)
    let earlier := selectEarlier (deadline b) (b.readReg64 (.gpr 20))
    have keep (reg : BitVec 5) (neq9 : reg ≠ 9#5) (neq20 : reg ≠ 20#5) :
        u.readReg64 (.gpr reg) = b.readReg64 (.gpr reg) := by
      have first := write_other compared 20 reg earlier (sitePC base 25) neq20
      have second := write_other b 9 reg (deadline b) (sitePC base 23) neq9
      exact first.trans second
    have chosen : u.readReg64 (.gpr 20) =
        (if marker s = 0#8 then s.readReg64 (.gpr 20) else selectEarlier (deadline s) (s.readReg64 (.gpr 20))) := by
      unfold u selectedSlot
      dsimp only
      have actual := write_same
        (((writeAt b 9 (deadline b) (sitePC base 23)).setPState
          (compareFlags (deadline b) (b.readReg64 (.gpr 20)))).setPC (sitePC base 24))
        20 (selectEarlier (deadline b) (b.readReg64 (.gpr 20))) (sitePC base 25) (by decide)
      change u.readReg64 (.gpr 20) = _
      exact actual.trans (by rw [bDeadline, bTime, if_neg empty])
    obtain ⟨run, rest⟩ := finish u c25 rfl
      ((keep 10 (by decide) (by decide)).trans bSlot)
      ((keep 11 (by decide) (by decide)).trans bCount)
      ((keep 28 (by decide) (by decide)).trans bArg) chosen
    rw [bSlot] at runActive
    exact ⟨_, by
      simpa [blockTrace, empty, activeSlotTrace, advanceSlotTrace] using first.append (second.append (runActive.append run)),
      rest.1, rest.2.1, rest.2.2.1, rest.2.2.2.1, rest.2.2.2.2.1, rest.2.2.2.2.2, ⟨rfl,rfl,rfl,rfl⟩⟩

end Discv5.Wakeup.ARM64
