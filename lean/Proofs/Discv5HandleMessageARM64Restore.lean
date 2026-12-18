import Proofs.Discv5HandleMessageARM64Save
import Proofs.Discv5BucketARM64Epilogue
import Requirements.Discv5NodeFindARM64

namespace Discv5.HandleMessage.ARM64
open Arm64 Discv5.Baseline
open Discv5.Bucket.ARM64 (Access continuation stack saveOrder savedBytes slot slot_second
  saved_pair loadPair load_offset sp_aligned)

set_option maxRecDepth 7500
set_option maxHeartbeats 750000

def privateSP (s : State) : Address := (stack s).base
def spilled (s : State) : Memory := s.mem.writeBytes (privateSP s) (savedBytes s 6)

theorem saved_words (s : State) {k : Nat} (fit : k < 6) :
    (spilled s).read64 (slot (privateSP s) (2*k)) = s.readReg64 (saveOrder k).1 ∧
    (spilled s).read64 (slot (privateSP s) (2*k+1)) = s.readReg64 (saveOrder k).2 := by
  exact saved_pair s 6 (by decide) fit

theorem site_edge (base : Address) (i j : Site) (delta : Address)
    (edge : BitVec.ofNat 64 (4*i.val)+delta = BitVec.ofNat 64 (4*j.val)) :
    sitePC base i+delta = sitePC base j := by
  simpa only [sitePC,BitVec.add_assoc] using congrArg (base + ·) edge

structure SavedFrame (s : State) (m : Memory) : Prop where
  loaded : ImageLoaded s.pc m
  words : ∀ k < 12, m.read64 (slot (privateSP s) k) = (spilled s).read64 (slot (privateSP s) k)
  grants : ∀ k < 12, m.canRead (slot (privateSP s) k) 8 = true

structure AfterCursor (initial : State) (i : Site) (s : State) : Prop where
  pc : s.pc = sitePC initial.pc i
  live : s.status = .Running
  saved : SavedFrame initial s.mem
  sp : s.sp = (privateSP initial)

theorem AfterCursor.instruction {initial s t : State} {i : Site} (entry : SaveEntry initial)
    (cursor : AfterCursor initial i s) (effect : (program initial.pc).evalInst instructions[i.val]! s = t)
    (event : observe s instructions[i.val]! = e)
    (fixed : i.val ≠ 33 := by decide) :
    Replay initial.pc (continuation initial) s [e] t := by
  have step := retire_at entry i cursor.saved.loaded cursor.live cursor.pc effect fixed
  rw [event] at step
  exact step

def restoreSite (n : Nat) : Site := ⟨(82 + n) % 89, Nat.mod_lt _ (by decide)⟩

def restoreAccess (s : State) (n : Nat) : Access :=
  ⟨sitePC s.pc (restoreSite n), some (Discv5.Bucket.ARM64.slot (privateSP s) (2 * (5 - n)), 16), none⟩

def restoreTrace (s : State) : Nat → List Access
  | 0 => []
  | n + 1 => restoreTrace s n ++ [(restoreAccess s n)]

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
  apply site_edge
  have sites : (82 + (n + 1)) % 89 = (82 + n) % 89 + 1 := by
    rw [Nat.mod_eq_of_lt (by omega : 82 + n < 89), Nat.mod_eq_of_lt (by omega : 82 + (n + 1) < 89)]
    omega
  change BitVec.ofNat 64 (4 * ((82+n)%89))+4#64 = BitVec.ofNat 64 (4 * ((82+(n+1))%89))
  rw [sites,show 4#64 = BitVec.ofNat 64 4 from rfl,← BitVec.ofNat_add]
  congr 1

private theorem restore_step {initial first : State} (entry : SaveEntry initial) (n : Nat) (hn : n < 5)
    (cursor : AfterCursor initial (restoreSite n) (restoreBody initial first n)) :
    Replay initial.pc (continuation initial) (restoreBody initial first n) [(restoreAccess initial n)]
      (restoreBody initial first (n + 1)) ∧ AfterCursor initial (restoreSite (n + 1)) (restoreBody initial first (n + 1)) := by
  let s := restoreBody initial first n
  let k := 5 - n
  have sp : s.sp = (privateSP initial) := cursor.sp
  have km : k ≤ 5 := by omega
  have baseAddress : s.sp + BitVec.ofNat 64 (16 * k) = Discv5.Bucket.ARM64.slot (privateSP initial) (2 * k) := by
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
    rw [restore_encoding n hn]
    change (Discv5.Bucket.ARM64.program initial.pc).evalInst
      (.ldp .W64 false (saveOrder k).1 (saveOrder k).2 (.Offset .sp (BitVec.ofNat 64 (16*k)))) s = _
    rw [load_offset _ _ _ _ _ aligned firstRead secondRead]
    unfold loadPair
    rw [baseAddress]
    change ((s.writeReg64 (saveOrder k).1 (s.mem.read64 (slot (privateSP initial) (2 * k)))).writeReg64
      (saveOrder k).2 (s.mem.read64 (slot (privateSP initial) (2 * k) + 8#64))).advancePC = _
    rw [slot_second]
    obtain ⟨a, b⟩ := saved_words initial (k:=k) (by omega)
    change (spilled initial).read64 (Discv5.Bucket.ARM64.slot (privateSP initial) (2 * k)) = _ at a
    change (spilled initial).read64 (Discv5.Bucket.ARM64.slot (privateSP initial) (2 * k + 1)) = _ at b
    rw [cursor.saved.words (2 * k) (by omega),
      cursor.saved.words (2 * k + 1) (by omega), a, b]
    have pc : s.pc + 4#64 = sitePC initial.pc (restoreSite (n + 1)) :=
      cursor.pc.symm ▸ restore_advance initial.pc n hn
    change ((s.writeReg64 (saveOrder k).1 (initial.readReg64 (saveOrder k).1)).writeReg64
      (saveOrder k).2 (initial.readReg64 (saveOrder k).2)).setPC (s.pc + 4#64) = _
    rw [pc]
    rfl
  have obs : observe s instructions[(restoreSite n).val]! = restoreAccess initial n := by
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
  exact ⟨cursor.instruction entry effect obs (by unfold restoreSite; dsimp; omega), rfl, live, stable.2.symm ▸ cursor.saved, stable.1.trans cursor.sp⟩

theorem popBody {initial first : State} (entry : SaveEntry initial) (cursor : AfterCursor initial 82 first) (n : Nat)
    (within : n ≤ 5) :
    Replay initial.pc (continuation initial) first (restoreTrace initial n) (restoreBody initial first n) ∧
      AfterCursor initial (restoreSite n) (restoreBody initial first n) := by
  induction n with
  | zero => exact ⟨.done _, cursor⟩
  | succ n ih =>
    obtain ⟨prefixRun, next⟩ := ih (by omega)
    obtain ⟨one, last⟩ := restore_step entry n (by omega) next
    exact ⟨prefixRun.append one, last⟩

def finishTrace (s : State) : List Access :=
  restoreTrace s 5 ++ [⟨sitePC s.pc 87, some (privateSP s, 16), none⟩, ⟨sitePC s.pc 88, none, none⟩]

def returnReady (initial s : State) : State :=
  (((s.writeReg64 .sp initial.sp).writeReg64 (.gpr 29) (initial.readReg64 (.gpr 29))).writeReg64
    .lr (continuation initial)).setPC (sitePC initial.pc 88)

private theorem topPair {initial s : State} (entry : SaveEntry initial) (cursor : AfterCursor initial 87 s) :
    Replay initial.pc (continuation initial) s [⟨sitePC initial.pc 87, some (privateSP initial, 16), none⟩]
      (returnReady initial s) := by
  have aligned : s.spAligned = true := sp_aligned (by rw [cursor.sp]; exact stack_aligned entry)
  have left : s.mem.canRead s.sp 8 = true := by
    rw [cursor.sp]
    have grant := cursor.saved.grants 0 (by decide)
    change s.mem.canRead ((privateSP initial) + 0#64) 8 = true at grant
    simpa only [BitVec.add_zero] using grant
  have right : s.mem.canRead (s.sp + 8#64) 8 = true := by
    rw [cursor.sp]
    exact cursor.saved.grants 1 (by decide)
  have effect : (program initial.pc).evalInst instructions[87]! s = returnReady initial s := by
    change (program initial.pc).evalInst (.ldp .W64 false (.gpr 29) .lr (.PostIndex .sp 96)) s = _
    change (if !s.spAligned then _ else _) = _
    rw [aligned]
    change (if !(s.mem.canRead s.sp 8 && s.mem.canRead (s.sp+8#64) 8) then _ else _) = _
    rw [left,right]
    simp only [Bool.and_self,Bool.not_true,Bool.false_eq_true,if_false]
    have restoreSP : s.sp + 96#64 = initial.sp := by
      rw [cursor.sp]
      exact BitVec.sub_add_cancel _ _
    have pair := saved_words initial (k:=0) (by decide)
    have a : (spilled initial).read64 (privateSP initial) = initial.readReg64 (.gpr 29) := by
      have x := pair.1
      change (spilled initial).read64 ((privateSP initial) + 0#64) = _ at x
      simpa only [BitVec.add_zero] using x
    have b : (spilled initial).read64 ((privateSP initial) + 8#64) = continuation initial := pair.2
    change (((s.writeReg64 .sp (s.sp + 96#64)).writeReg64 (.gpr 29) (s.mem.read64 s.sp)).writeReg64 .lr
      (s.mem.read64 (s.sp + 8#64))).advancePC = _
    have sa := cursor.saved.words 0 (by decide)
    have sb := cursor.saved.words 1 (by decide)
    change s.mem.read64 ((privateSP initial) + 0#64) =
      (spilled initial).read64 ((privateSP initial) + 0#64) at sa
    rw [BitVec.add_zero] at sa
    change s.mem.read64 ((privateSP initial) + 8#64) =
      (spilled initial).read64 ((privateSP initial) + 8#64) at sb
    rw [restoreSP, cursor.sp, sa, sb, a, b]
    change _ = _
    have pc := site_edge initial.pc 87 88 4#64 (by decide)
    unfold returnReady
    exact congrArg (fun x : Address => (((s.writeReg64 .sp initial.sp).writeReg64 (.gpr 29)
      (initial.readReg64 (.gpr 29))).writeReg64 .lr (continuation initial)).setPC x) (cursor.pc.symm ▸ pc)
  have obs : observe s instructions[87]! = ⟨sitePC initial.pc 87, some ((privateSP initial), 16), none⟩ := by
    change (⟨s.pc, some (s.sp, 16), none⟩ : Access) = _
    rw [cursor.pc, cursor.sp]
  exact cursor.instruction entry effect obs

theorem finish {initial first : State} (entry : SaveEntry initial)
    (cursor : AfterCursor initial 82 first) :
    ∃ t, Replay initial.pc (continuation initial) first (finishTrace initial) t ∧
      t.pc = continuation initial ∧ t.sp = initial.sp ∧ t.status = .Running ∧
      t.mem = first.mem ∧ t.readReg64 .x0 = first.readReg64 .x0 ∧ (∀ r : BitVec 5, 19 ≤ r.toNat → r.toNat ≤ 30 → t.readReg64 (.gpr r) = initial.readReg64 (.gpr r)) ∧ t.readReg64 (.gpr 18) = first.readReg64 (.gpr 18) ∧
      Discv5.NodeFind.ARM64.keptMachine t = Discv5.NodeFind.ARM64.keptMachine first := by
  obtain ⟨prefixRun, restored⟩ := popBody entry cursor 5 (by decide)
  let mid := restoreBody initial first 5
  let prepared := returnReady initial mid
  let t := prepared.setPC (continuation initial)
  have c29 : AfterCursor initial 87 mid := restored
  have top := topPair entry c29
  have lastStep : (program initial.pc).evalInst instructions[88]! prepared = t := by
    rfl
  have last := retire_at (current := prepared) entry 88 c29.saved.loaded cursor.live rfl lastStep
  refine ⟨t, prefixRun.append (top.append last), rfl, rfl, cursor.live, rfl, rfl, ?_, rfl, rfl⟩
  intro r lo hi
  have saved : r = 19#5 ∨ r = 20#5 ∨ r = 21#5 ∨ r = 22#5 ∨ r = 23#5 ∨ r = 24#5 ∨
      r = 25#5 ∨ r = 26#5 ∨ r = 27#5 ∨ r = 28#5 ∨ r = 29#5 ∨ r = 30#5 := by
        revert r
        decide +kernel
  rcases saved with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl

end Discv5.HandleMessage.ARM64
