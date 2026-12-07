import Proofs.Discv5CandidateInsertARM64Saved

namespace Discv5.CandidateInsert.ARM64

open Arm64 Discv5.Baseline
open Discv5.Bucket.ARM64 (saveOrder slot_second loadPair load_offset load_last sp_aligned)

def restoreSite (n : Nat) : Site := ⟨(66 + n) % 73, Nat.mod_lt _ (by decide)⟩

def restoreEvent (s : State) (n : Nat) : Access :=
  event s.pc (restoreSite n) (some (Discv5.Bucket.ARM64.slot (frame s).base (2*(5-n)), 16))

def restoreTrace (s : State) : Nat → List Access
  | 0 => []
  | n + 1 => restoreTrace s n ++ [restoreEvent s n]

def restoreBody (initial first : State) : Nat → State
  | 0 => first
  | n + 1 =>
    let s := restoreBody initial first n
    let pair := saveOrder (5-n)
    ((s.writeReg64 pair.1 (initial.readReg64 pair.1)).writeReg64
      pair.2 (initial.readReg64 pair.2)).setPC (sitePC initial.pc (restoreSite (n+1)))

private theorem restore_encoding (n : Nat) (bound : n < 5) :
    instructions[(restoreSite n).val]! = .ldp .W64 false (saveOrder (5-n)).1 (saveOrder (5-n)).2
      (.Offset .sp (BitVec.ofNat 64 (16*(5-n)))) := by
  have sites : n = 0 ∨ n = 1 ∨ n = 2 ∨ n = 3 ∨ n = 4 := by omega
  rcases sites with rfl | rfl | rfl | rfl | rfl <;> rfl

private theorem restore_advance (base : Address) (n : Nat) (bound : n < 5) :
    sitePC base (restoreSite n) + 4#64 = sitePC base (restoreSite (n+1)) := by
  apply site_add
  unfold restoreSite
  change BitVec.ofNat 64 (4*((66+n)%73)) + BitVec.ofNat 64 4 = BitVec.ofNat 64 (4*((66+(n+1))%73))
  rw [← BitVec.ofNat_add, Nat.mod_eq_of_lt (by omega : 66+n < 73),
    Nat.mod_eq_of_lt (by omega : 66+(n+1) < 73)]
  congr 1

private theorem restore_kept (initial first : State) (n : Nat) (bound : n ≤ 5) :
    let s := restoreBody initial first n
    s.sp = first.sp ∧ s.mem = first.mem ∧ s.status = first.status ∧ s.readReg64 .x0 = first.readReg64 .x0 ∧
      IOFrame first s := by
  have sites : n = 0 ∨ n = 1 ∨ n = 2 ∨ n = 3 ∨ n = 4 ∨ n = 5 := by omega
  rcases sites with rfl | rfl | rfl | rfl | rfl | rfl <;> exact ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩

theorem restore_step {initial first : State} (entry : Entry initial) (n : Nat) (bound : n < 5)
    (cursor : Cursor initial (restoreSite n) (restoreBody initial first n))
    (stack : first.sp = (frame initial).base) (data : DataFrame initial first.mem) (saved : SavedFrame initial first.mem) :
    Replay initial.pc (returnPC initial) (restoreBody initial first n) [restoreEvent initial n]
      (restoreBody initial first (n+1)) ∧ Cursor initial (restoreSite (n+1)) (restoreBody initial first (n+1)) := by
  let s := restoreBody initial first n
  let k := 5-n
  let pair := saveOrder k
  have kept := restore_kept initial first n (by omega)
  have sp : s.sp = (frame initial).base := kept.1.trans stack
  have aligned : s.spAligned = true := by
    apply sp_aligned
    rw [sp, frame_base_nat entry]
    have low := entry.stackLower
    have align := entry.stackAligned
    omega
  have baseAddress : s.sp + BitVec.ofNat 64 (16*k) = Discv5.Bucket.ARM64.slot (frame initial).base (2*k) := by
    rw [sp, Discv5.Bucket.ARM64.slot, show 16*k = 8*(2*k) by omega]
  have firstRead : s.mem.canRead (s.sp + BitVec.ofNat 64 (16*k)) 8 = true := by
    rw [sp, kept.2.1]
    exact data.readable _ _ (stack_read entry (by dsimp [k]; omega))
  have secondRead : s.mem.canRead (s.sp + BitVec.ofNat 64 (16*k) + 8#64) 8 = true := by
    rw [sp, kept.2.1, BitVec.add_assoc, show 8#64 = BitVec.ofNat 64 8 from rfl, ← BitVec.ofNat_add]
    exact data.readable _ _ (stack_read entry (by dsimp [k]; omega))
  have effect : (program initial.pc).evalInst instructions[(restoreSite n).val]! s = restoreBody initial first (n+1) := by
    rw [restore_encoding n bound]
    change (Discv5.Bucket.ARM64.program initial.pc).evalInst
      (.ldp .W64 false pair.1 pair.2 (.Offset .sp (BitVec.ofNat 64 (16*k)))) s = _
    rw [load_offset _ _ _ _ _ aligned firstRead secondRead]
    unfold loadPair
    rw [baseAddress]
    change ((s.writeReg64 pair.1 (s.mem.read64 (Discv5.Bucket.ARM64.slot (frame initial).base (2*k)))).writeReg64
      pair.2 (s.mem.read64 (Discv5.Bucket.ARM64.slot (frame initial).base (2*k) + 8#64))).advancePC = _
    rw [slot_second, kept.2.1]
    obtain ⟨firstValue, secondValue⟩ := saved_values entry saved (k := k) (by dsimp [k]; omega)
    rw [firstValue, secondValue]
    change ((s.writeReg64 pair.1 (initial.readReg64 pair.1)).writeReg64 pair.2
      (initial.readReg64 pair.2)).setPC (s.pc + 4#64) = _
    rw [cursor.here, restore_advance initial.pc n bound]
    rfl
  have seen : observe initial.pc s instructions[(restoreSite n).val]! = restoreEvent initial n := by
    rw [restore_encoding n bound]
    change Discv5.Bucket.ARM64.Access.mk s.pc (some (s.sp + BitVec.ofNat 64 (16*k), 16)) none = _
    rw [cursor.here, baseAddress]
    rfl
  have step := retire_at entry (restoreSite n) cursor.loaded cursor.live cursor.here effect
  rw [seen] at step
  have stable := restore_kept initial first (n+1) (by omega)
  refine ⟨step, ⟨stable.2.1.symm ▸ data.caller_image entry, rfl,
    stable.2.2.1.trans (kept.2.2.1.symm.trans cursor.live), ?_⟩⟩
  have firstIO : IOFrame initial first :=
    cursor.io.trans (t := restoreBody initial first n) ⟨kept.2.2.2.2.1.symm, kept.2.2.2.2.2.symm⟩
  exact firstIO.trans stable.2.2.2.2

theorem restore_body {initial first : State} {value : Address} (entry : Entry initial)
    (ready : ReturnReady initial first value) (data : DataFrame initial first.mem) (saved : SavedFrame initial first.mem)
    (n : Nat) (bound : n ≤ 5) :
    Replay initial.pc (returnPC initial) first (restoreTrace initial n) (restoreBody initial first n) ∧
      Cursor initial (restoreSite n) (restoreBody initial first n) := by
  induction n with
  | zero => exact ⟨.done _, ready.cursor⟩
  | succ n ih =>
    obtain ⟨head, cursor⟩ := ih (by omega)
    obtain ⟨tail, last⟩ := restore_step entry n (by omega) cursor ready.stack data saved
    exact ⟨head.append tail, last⟩

def restoredLink (initial s : State) : State :=
  (((s.writeReg64 .sp initial.sp).writeReg64 (.gpr 29) (initial.readReg64 (.gpr 29))).writeReg64
    .lr (returnPC initial)).setPC (sitePC initial.pc 72)

private theorem restore_link {initial s : State} (entry : Entry initial) (cursor : Cursor initial 71 s)
    (stack : s.sp = (frame initial).base) (data : DataFrame initial s.mem) (saved : SavedFrame initial s.mem) :
    Replay initial.pc (returnPC initial) s [event initial.pc 71 (some ((frame initial).base, 16))]
      (restoredLink initial s) := by
  have aligned : s.spAligned = true := by
    apply sp_aligned
    rw [stack, frame_base_nat entry]
    have low := entry.stackLower
    have align := entry.stackAligned
    omega
  have left : s.mem.canRead s.sp 8 = true := by
    rw [stack]
    apply data.readable
    simpa only [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero] using
      stack_read entry (off := 0) (width := 8) (by decide)
  have right : s.mem.canRead (s.sp + 8#64) 8 = true := by
    rw [stack]
    exact data.readable _ _ (stack_read entry (off := 8) (width := 8) (by decide))
  have effect : (program initial.pc).evalInst instructions[71]! s = restoredLink initial s := by
    change (Discv5.Bucket.ARM64.program initial.pc).evalInst (.ldp .W64 false (.gpr 29) .lr (.PostIndex .sp 96)) s = _
    rw [load_last _ _ aligned left right]
    unfold loadPair
    have sp : s.sp + 96#64 = initial.sp := by
      rw [stack]
      exact BitVec.sub_add_cancel _ _
    obtain ⟨x29, link⟩ := saved_values entry saved (k := 0) (by decide)
    change s.mem.read64 ((frame initial).base + 0#64) = _ at x29
    rw [BitVec.add_zero] at x29
    change s.mem.read64 ((frame initial).base + 8#64) = returnPC initial at link
    change (((s.writeReg64 .sp (s.sp + 96#64)).writeReg64 (.gpr 29) (s.mem.read64 s.sp)).writeReg64 .lr
      (s.mem.read64 (s.sp + 8#64))).setPC (s.pc + 4#64) = _
    rw [sp, stack, x29, link, cursor.here, site_add initial.pc 71 72 4#64 rfl]
    rfl
  have seen : observe initial.pc s instructions[71]! = event initial.pc 71 (some ((frame initial).base, 16)) := by
    change Discv5.Bucket.ARM64.Access.mk s.pc (some (s.sp, 16)) none = _
    rw [cursor.here, stack]
    rfl
  have step := retire_at entry 71 cursor.loaded cursor.live cursor.here effect
  change Replay initial.pc (returnPC initial) s [observe initial.pc s instructions[71]!] (restoredLink initial s) at step
  rwa [seen] at step

def epilogue (initial : State) : List Access :=
  restoreTrace initial 5 ++ [event initial.pc 71 (some ((frame initial).base, 16)), event initial.pc 72]

theorem finish_return {initial s : State} {value : Address} (entry : Entry initial) (ready : ReturnReady initial s value)
    (data : DataFrame initial s.mem) (saved : SavedFrame initial s.mem) :
    ∃ t, Replay initial.pc (returnPC initial) s (epilogue initial) t ∧ Preserved initial t ∧
      t.mem = s.mem ∧ t.readReg64 .x0 = value ∧ t.trace = s.trace ∧ t.oracleIdx = s.oracleIdx := by
  let mid := restoreBody initial s 5
  let prepared := restoredLink initial mid
  let t := prepared.setPC (returnPC initial)
  obtain ⟨body, cursor⟩ := restore_body entry ready data saved 5 (by decide)
  have at71 : Cursor initial 71 mid := cursor
  have kept := restore_kept initial s 5 (by decide)
  have top := restore_link entry at71 (kept.1.trans ready.stack) (kept.2.1.symm ▸ data) (kept.2.1.symm ▸ saved)
  have effect : (program initial.pc).evalInst instructions[72]! prepared = t := rfl
  have last := retire_at (current := prepared) entry 72 cursor.loaded cursor.live rfl effect
  have tail : Replay initial.pc (returnPC initial) prepared [event initial.pc 72] t := last
  refine ⟨t, body.append (top.append tail), ⟨rfl, rfl, ready.cursor.live, ?_⟩, rfl, ready.resultReg, rfl, rfl⟩
  intro register lower upper
  have normalized : BitVec.ofNat 5 register.toNat = register := by
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt register.isLt]
  have number : register.toNat = 19 ∨ register.toNat = 20 ∨ register.toNat = 21 ∨ register.toNat = 22 ∨
      register.toNat = 23 ∨ register.toNat = 24 ∨ register.toNat = 25 ∨ register.toNat = 26 ∨
      register.toNat = 27 ∨ register.toNat = 28 ∨ register.toNat = 29 ∨ register.toNat = 30 := by omega
  rcases number with trueValue | trueValue | trueValue | trueValue | trueValue | trueValue |
    trueValue | trueValue | trueValue | trueValue | trueValue | trueValue
  all_goals rw [← normalized, trueValue] <;> rfl

end Discv5.CandidateInsert.ARM64
