import Proofs.Discv5LocalRecordARM64Copy
import Proofs.Discv5BucketARM64Epilogue
import Requirements.Discv5LocalRecordARM64

namespace Discv5.LocalRecord.ARM64

open Arm64 Discv5.Baseline
open Discv5.Bucket.ARM64 (Access)
open Discv5.Bucket.ARM64 (saveOrder savedBytes saved_length slot slot_second saved_pair loadPair load_offset
  load_last sp_aligned read64_same offset_in)

set_option Elab.async false
set_option maxRecDepth 5000
set_option maxHeartbeats 800000

def spilled (s : State) : Memory := s.mem.writeBytes (stack s).base (savedBytes s 6)

structure SavedFrame (s : State) (m : Memory) : Prop where
  loaded : ImageLoaded s.pc m
  words : ∀ k < 12, m.read64 (slot (stack s).base k) = (spilled s).read64 (slot (stack s).base k)
  grants : ∀ k < 12, m.canRead (slot (stack s).base k) 8 = true

def StackPreserved (s : State) (m : Memory) : Prop :=
  ∀ a, (stack s).Contains a → m.cells a = (spilled s).cells a

theorem return_frame {s : State} {m : Memory} (entry : Entry s) (frame : Frame s m)
    (saved : StackPreserved s m) : SavedFrame s m := by
  have cells (k : Nat) (fit : k < 12) (i : Nat) (hi : i < 8) :
      m.cells (slot (stack s).base k + BitVec.ofNat 64 i) =
        (spilled s).cells (slot (stack s).base k + BitVec.ofNat 64 i) := by
    apply saved
    rw [slot, BitVec.add_assoc, ← BitVec.ofNat_add]
    exact offset_in (stack_valid entry) (by change 8 * k + i < 96; omega)
  refine ⟨original_image entry frame, fun k fit => read64_same (cells k fit), ?_⟩
  intro k fit
  apply frame.readable
  rw [slot]
  have grant := entry.stackRead
  have split : 96 = 8 * k + (8 + (96 - 8 * k - 8)) := by omega
  rw [split, Discv5.Copy.ARM64.canRead_split (p := 8 * k)] at grant
  have rest := (Bool.and_eq_true_iff.mp grant).2
  rw [Discv5.Copy.ARM64.canRead_split (p := 8)] at rest
  exact (Bool.and_eq_true_iff.mp rest).1

structure AfterCursor (initial : State) (i : Site) (s : State) : Prop where
  pc : s.pc = sitePC initial.pc i
  live : s.status = .Running
  saved : SavedFrame initial s.mem
  sp : s.sp = (stack initial).base

theorem AfterCursor.instruction {initial s t : State} {i : Site} (entry : Entry initial)
    (cursor : AfterCursor initial i s) (effect : (program initial.pc).evalInst instructions[i.val]! s = t)
    (event : observe s instructions[i.val]! = e) :
    Replay initial.pc (retPC initial) s [e] t := by
  have step := retire_body entry i cursor.saved.loaded cursor.live cursor.pc effect
  rw [event] at step
  exact step

def restoreSite (n : Nat) : Site := ⟨(24 + n) % 31, Nat.mod_lt _ (by decide)⟩

def restoreEvent (s : State) (n : Nat) : Access :=
  ⟨sitePC s.pc (restoreSite n), some (Discv5.Bucket.ARM64.slot (stack s).base (2 * (5 - n)), 16), none⟩

def restoreTrace (s : State) : Nat → List Access
  | 0 => []
  | n + 1 => restoreTrace s n ++ [restoreEvent s n]

def restoreBody (initial first : State) : Nat → State
  | 0 => first
  | n + 1 =>
    let s := restoreBody initial first n
    let k := 5 - n
    ((s.writeReg64 (saveOrder k).1 (initial.readReg64 (saveOrder k).1)).writeReg64
      (saveOrder k).2 (initial.readReg64 (saveOrder k).2)).setPC (sitePC initial.pc (restoreSite (n + 1)))

private theorem restore_encoding (n : Nat) (hn : n < 5) :
    instructions[(restoreSite n).val]! =
      .ldp .W64 false (saveOrder (5 - n)).1 (saveOrder (5 - n)).2
        (.Offset .sp (BitVec.ofNat 64 (16 * (5 - n)))) := by
  have options : n = 0 ∨ n = 1 ∨ n = 2 ∨ n = 3 ∨ n = 4 := by omega
  rcases options with rfl | rfl | rfl | rfl | rfl <;> rfl

private theorem restore_advance (base : Address) (n : Nat) (hn : n < 5) :
    sitePC base (restoreSite n) + 4#64 = sitePC base (restoreSite (n + 1)) := by
  apply next_pc
  change (24 + (n + 1)) % 31 = (24 + n) % 31 + 1
  rw [Nat.mod_eq_of_lt (by omega : 24 + n < 31), Nat.mod_eq_of_lt (by omega : 24 + (n + 1) < 31)]
  omega

private theorem restore_step {initial first : State} (entry : Entry initial) (n : Nat) (hn : n < 5)
    (cursor : AfterCursor initial (restoreSite n) (restoreBody initial first n)) :
    Replay initial.pc (retPC initial) (restoreBody initial first n) [restoreEvent initial n]
      (restoreBody initial first (n + 1)) ∧ AfterCursor initial (restoreSite (n + 1)) (restoreBody initial first (n + 1)) := by
  let s := restoreBody initial first n
  let k := 5 - n
  have sp : s.sp = (stack initial).base := cursor.sp
  have km : k ≤ 5 := by omega
  have baseAddress : s.sp + BitVec.ofNat 64 (16 * k) = Discv5.Bucket.ARM64.slot (stack initial).base (2 * k) := by
    rw [sp, Discv5.Bucket.ARM64.slot, show 16 * k = 8 * (2 * k) by omega]
  have firstRead : s.mem.canRead (s.sp + BitVec.ofNat 64 (16 * k)) 8 = true := by
    rw [baseAddress]
    exact cursor.saved.grants _ (by omega)
  have secondRead : s.mem.canRead (s.sp + BitVec.ofNat 64 (16 * k) + 8) 8 = true := by
    change s.mem.canRead (s.sp + BitVec.ofNat 64 (16 * k) + 8#64) 8 = true
    rw [baseAddress, slot_second]
    exact cursor.saved.grants _ (by omega)
  have aligned : s.spAligned = true :=
    sp_aligned (by rw [sp]; exact stack_aligned entry)
  have effect : (program initial.pc).evalInst instructions[(restoreSite n).val]! s =
      restoreBody initial first (n + 1) := by
    rw [restore_encoding n hn, eval_shared, load_offset _ _ _ _ _ aligned firstRead secondRead]
    unfold loadPair
    rw [baseAddress]
    change ((s.writeReg64 (saveOrder k).1 (s.mem.read64 (slot (stack initial).base (2 * k)))).writeReg64
      (saveOrder k).2 (s.mem.read64 (slot (stack initial).base (2 * k) + 8#64))).advancePC = _
    rw [slot_second]
    obtain ⟨a, b⟩ := saved_pair initial 6 (by decide) (k := k) (by omega)
    change (spilled initial).read64 (Discv5.Bucket.ARM64.slot (stack initial).base (2 * k)) = _ at a
    change (spilled initial).read64 (Discv5.Bucket.ARM64.slot (stack initial).base (2 * k + 1)) = _ at b
    rw [cursor.saved.words (2 * k) (by omega),
      cursor.saved.words (2 * k + 1) (by omega), a, b]
    have pc : s.pc + 4#64 = sitePC initial.pc (restoreSite (n + 1)) :=
      cursor.pc.symm ▸ restore_advance initial.pc n hn
    change ((s.writeReg64 (saveOrder k).1 (initial.readReg64 (saveOrder k).1)).writeReg64
      (saveOrder k).2 (initial.readReg64 (saveOrder k).2)).setPC (s.pc + 4#64) = _
    rw [pc]
    rfl
  have obs : observe s instructions[(restoreSite n).val]! = restoreEvent initial n := by
    rw [restore_encoding n hn]
    change (⟨s.pc, some (s.sp + BitVec.ofNat 64 (16 * k), 16), none⟩ : Access) = _
    rw [cursor.pc, baseAddress]
    rfl
  have stays (w : State) (p : Address) :
      (w.writeReg64 (saveOrder k).1 (initial.readReg64 (saveOrder k).1) |>.writeReg64 (saveOrder k).2
        (initial.readReg64 (saveOrder k).2) |>.setPC p).sp = w.sp ∧
      (w.writeReg64 (saveOrder k).1 (initial.readReg64 (saveOrder k).1) |>.writeReg64 (saveOrder k).2
        (initial.readReg64 (saveOrder k).2) |>.setPC p).mem = w.mem := by
    have options : n = 0 ∨ n = 1 ∨ n = 2 ∨ n = 3 ∨ n = 4 := by omega
    rcases options with rfl | rfl | rfl | rfl | rfl <;> exact ⟨rfl, rfl⟩
  have stable := stays s (sitePC initial.pc (restoreSite (n + 1)))
  have live : (restoreBody initial first (n + 1)).status = .Running := by
    have options : n = 0 ∨ n = 1 ∨ n = 2 ∨ n = 3 ∨ n = 4 := by omega
    have old : s.status = .Running := cursor.live
    change (((s.writeReg64 (saveOrder k).1 (initial.readReg64 (saveOrder k).1)).writeReg64
      (saveOrder k).2 (initial.readReg64 (saveOrder k).2)).setPC
        (sitePC initial.pc (restoreSite (n + 1)))).status = .Running
    simp only [State.setPC, State.writeReg64, old]
  exact ⟨cursor.instruction entry effect obs, rfl, live, stable.2.symm ▸ cursor.saved, stable.1.trans cursor.sp⟩

theorem popBody {initial first : State} (entry : Entry initial) (cursor : AfterCursor initial 24 first) (n : Nat)
    (within : n ≤ 5) :
    Replay initial.pc (retPC initial) first (restoreTrace initial n) (restoreBody initial first n) ∧
      AfterCursor initial (restoreSite n) (restoreBody initial first n) := by
  induction n with
  | zero => exact ⟨.done _, cursor⟩
  | succ n ih =>
    obtain ⟨prefixRun, next⟩ := ih (by omega)
    obtain ⟨one, last⟩ := restore_step entry n (by omega) next
    exact ⟨prefixRun.append one, last⟩

def finishTrace (s : State) : List Access :=
  restoreTrace s 5 ++ [⟨sitePC s.pc 29, some ((stack s).base, 16), none⟩,
    ⟨sitePC s.pc 30, none, none⟩]

def returnReady (initial s : State) : State :=
  (((s.writeReg64 .sp initial.sp).writeReg64 (.gpr 29) (initial.readReg64 (.gpr 29))).writeReg64
    .lr (retPC initial)).setPC (sitePC initial.pc 30)

private theorem topPair {initial s : State} (entry : Entry initial) (cursor : AfterCursor initial 29 s) :
    Replay initial.pc (retPC initial) s [⟨sitePC initial.pc 29, some ((stack initial).base, 16), none⟩]
      (returnReady initial s) := by
  have aligned : s.spAligned = true := sp_aligned (by rw [cursor.sp]; exact stack_aligned entry)
  have left : s.mem.canRead s.sp 8 = true := by
    rw [cursor.sp]
    have grant := cursor.saved.grants 0 (by decide)
    change s.mem.canRead ((stack initial).base + 0#64) 8 = true at grant
    simpa only [BitVec.add_zero] using grant
  have right : s.mem.canRead (s.sp + 8) 8 = true := by
    rw [cursor.sp]
    exact cursor.saved.grants 1 (by decide)
  have effect : (program initial.pc).evalInst instructions[29]! s = returnReady initial s := by
    change (program initial.pc).evalInst (.ldp .W64 false (.gpr 29) .lr (.PostIndex .sp 96)) s = _
    rw [eval_shared, load_last _ _ aligned left right]
    unfold loadPair
    have restoreSP : s.sp + 96#64 = initial.sp := by
      rw [cursor.sp]
      exact BitVec.sub_add_cancel _ _
    have pair := saved_pair initial 6 (by decide) (k := 0) (by decide)
    have a : (spilled initial).read64 (stack initial).base = initial.readReg64 (.gpr 29) := by
      have x := pair.1
      change (spilled initial).read64 ((stack initial).base + 0#64) = _ at x
      simpa only [BitVec.add_zero] using x
    have b : (spilled initial).read64 ((stack initial).base + 8#64) = retPC initial := pair.2
    change (((s.writeReg64 .sp (s.sp + 96#64)).writeReg64 (.gpr 29) (s.mem.read64 s.sp)).writeReg64 .lr
      (s.mem.read64 (s.sp + 8#64))).advancePC = _
    have sa := cursor.saved.words 0 (by decide)
    have sb := cursor.saved.words 1 (by decide)
    change s.mem.read64 ((stack initial).base + 0#64) =
      (spilled initial).read64 ((stack initial).base + 0#64) at sa
    rw [BitVec.add_zero] at sa
    change s.mem.read64 ((stack initial).base + 8#64) =
      (spilled initial).read64 ((stack initial).base + 8#64) at sb
    rw [restoreSP, cursor.sp, sa, sb, a, b]
    change _ = _
    have pc := next_pc initial.pc (by decide : (30 : Site).val = (29 : Site).val + 1)
    unfold returnReady
    exact congrArg (fun x : Address => (((s.writeReg64 .sp initial.sp).writeReg64 (.gpr 29)
      (initial.readReg64 (.gpr 29))).writeReg64 .lr (retPC initial)).setPC x) (cursor.pc.symm ▸ pc)
  have obs : observe s instructions[29]! = ⟨sitePC initial.pc 29, some ((stack initial).base, 16), none⟩ := by
    change (⟨s.pc, some (s.sp, 16), none⟩ : Access) = _
    rw [cursor.pc, cursor.sp]
  exact cursor.instruction entry effect obs

theorem finish {initial first : State} (entry : Entry initial)
    (cursor : AfterCursor initial 24 first) :
    ∃ t, Replay initial.pc (retPC initial) first (finishTrace initial) t ∧
      t.pc = retPC initial ∧ t.sp = initial.sp ∧ t.status = .Running ∧
      t.mem = first.mem ∧ t.readReg64 .x0 = first.readReg64 .x0 ∧ Nonvolatile initial t ∧ t.tpidrEl0 = first.tpidrEl0 ∧ t.symtab = first.symtab := by
  obtain ⟨prefixRun, restored⟩ := popBody entry cursor 5 (by decide)
  let mid := restoreBody initial first 5
  let prepared := returnReady initial mid
  let t := prepared.setPC (retPC initial)
  have c29 : AfterCursor initial 29 mid := restored
  have top := topPair entry c29
  have lastStep : (program initial.pc).evalInst instructions[30]! prepared = t := by
    rfl
  have last := retire_body (current := prepared) entry 30 c29.saved.loaded cursor.live rfl lastStep
  refine ⟨t, prefixRun.append (top.append last), rfl, rfl, cursor.live, rfl, rfl, ?_, rfl, rfl⟩
  intro r lo hi
  have saved : r = 19#5 ∨ r = 20#5 ∨ r = 21#5 ∨ r = 22#5 ∨ r = 23#5 ∨ r = 24#5 ∨
      r = 25#5 ∨ r = 26#5 ∨ r = 27#5 ∨ r = 28#5 ∨ r = 29#5 ∨ r = 30#5 := by bv_omega
  rcases saved with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl

end Discv5.LocalRecord.ARM64
