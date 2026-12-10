import Proofs.Discv5NodeAddARM64Prologue
import Proofs.Discv5BucketARM64Epilogue

namespace Discv5.NodeAdd.ARM64
open Arm64 Discv5.Baseline
open Discv5.Bucket.ARM64 (saveOrder savedBytes slot slot_second saved_pair loadPair load_offset sp_aligned)

set_option maxRecDepth 7500
set_option maxHeartbeats 350000
set_option Elab.async false

def spilled (s : State) : Memory := s.mem.writeBytes (privateSP s) (savedBytes s 6)

theorem same_saved_bytes (s : State) (p : Address) (n : Nat) :
    savedBytes (s.writeReg64 .sp p) n = savedBytes s n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [savedBytes,ih]
    cases n with
    | zero => rfl
    | succ n =>
      cases n with
      | zero => rfl
      | succ n =>
        cases n with
        | zero => rfl
        | succ n =>
          cases n with
          | zero => rfl
          | succ n => cases n <;> rfl

theorem saved_words (s : State) {k : Nat} (fit : k < 6) :
    (spilled s).read64 (slot (privateSP s) (2*k)) = s.readReg64 (saveOrder k).1 ∧
    (spilled s).read64 (slot (privateSP s) (2*k+1)) = s.readReg64 (saveOrder k).2 := by
  let u := s.writeReg64 .sp (s.sp-32#64)
  have addr : (Discv5.Bucket.ARM64.stack u).base = privateSP s := by
    change s.sp-32#64-96#64 = s.sp-128#64
    rw [BitVec.sub_sub]
    rfl
  have values := saved_pair u 6 (by decide) (k:=k) fit
  dsimp only at values
  rw [addr,show u = s.writeReg64 .sp (s.sp-32#64) from rfl,same_saved_bytes] at values
  have options : k=0 ∨ k=1 ∨ k=2 ∨ k=3 ∨ k=4 ∨ k=5 := by omega
  rcases options with rfl | rfl | rfl | rfl | rfl | rfl <;> exact values

structure SavedFrame (s : State) (m : Memory) : Prop where
  loaded : ImageLoaded s.pc m
  words : ∀ k < 12, m.read64 (slot (privateSP s) k) = (spilled s).read64 (slot (privateSP s) k)
  grants : ∀ k < 12, m.canRead (slot (privateSP s) k) 8 = true

structure AfterCursor (initial : State) (i : Site) (s : State) : Prop where
  pc : s.pc = sitePC initial.pc i
  live : s.status = .Running
  saved : SavedFrame initial s.mem
  sp : s.sp = (privateSP initial)

theorem AfterCursor.instruction {initial s t : State} {i : Site} (entry : Entry initial enr)
    (cursor : AfterCursor initial i s) (effect : (program initial.pc).evalInst instructions[i.val]! s = t)
    (event : observe s instructions[i.val]! = e) :
    Replay initial.pc (continuation initial) s [.caller e] t := by
  have step := retire_inside entry i cursor.saved.loaded cursor.live cursor.pc effect
  rw [event] at step
  exact step

def restoreSite (n : Nat) : Site := ⟨(104 + n) % 111, Nat.mod_lt _ (by decide)⟩

def restoreAccess (s : State) (n : Nat) : Access :=
  ⟨sitePC s.pc (restoreSite n), some (Discv5.Bucket.ARM64.slot (privateSP s) (2 * (5 - n)), 16), none⟩

def restoreTrace (s : State) : Nat → List Event
  | 0 => []
  | n + 1 => restoreTrace s n ++ [.caller (restoreAccess s n)]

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
  have sites : (104 + (n + 1)) % 111 = (104 + n) % 111 + 1 := by
    rw [Nat.mod_eq_of_lt (by omega : 104 + n < 111), Nat.mod_eq_of_lt (by omega : 104 + (n + 1) < 111)]
    omega
  change BitVec.ofNat 64 (4 * ((104+n)%111))+4#64 = BitVec.ofNat 64 (4 * ((104+(n+1))%111))
  rw [sites,show 4#64 = BitVec.ofNat 64 4 from rfl,← BitVec.ofNat_add]
  congr 1

private theorem restore_step {initial first : State} (entry : Entry initial enr) (n : Nat) (hn : n < 5)
    (cursor : AfterCursor initial (restoreSite n) (restoreBody initial first n)) :
    Replay initial.pc (continuation initial) (restoreBody initial first n) [.caller (restoreAccess initial n)]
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
    sp_aligned (by rw [sp]; exact local_aligned entry)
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
  exact ⟨cursor.instruction entry effect obs, rfl, live, stable.2.symm ▸ cursor.saved, stable.1.trans cursor.sp⟩

theorem popBody {initial first : State} (entry : Entry initial enr) (cursor : AfterCursor initial 104 first) (n : Nat)
    (within : n ≤ 5) :
    Replay initial.pc (continuation initial) first (restoreTrace initial n) (restoreBody initial first n) ∧
      AfterCursor initial (restoreSite n) (restoreBody initial first n) := by
  induction n with
  | zero => exact ⟨.done _, cursor⟩
  | succ n ih =>
    obtain ⟨prefixRun, next⟩ := ih (by omega)
    obtain ⟨one, last⟩ := restore_step entry n (by omega) next
    exact ⟨prefixRun.append one, last⟩

def finishTrace (s : State) : List Event :=
  restoreTrace s 5 ++ [.caller ⟨sitePC s.pc 109, some (privateSP s, 16), none⟩, marked s 110]

def returnReady (initial s : State) : State :=
  (((s.writeReg64 .sp initial.sp).writeReg64 (.gpr 29) (initial.readReg64 (.gpr 29))).writeReg64
    .lr (continuation initial)).setPC (sitePC initial.pc 110)

private theorem topPair {initial s : State} (entry : Entry initial enr) (cursor : AfterCursor initial 109 s) :
    Replay initial.pc (continuation initial) s [.caller ⟨sitePC initial.pc 109, some (privateSP initial, 16), none⟩]
      (returnReady initial s) := by
  have aligned : s.spAligned = true := sp_aligned (by rw [cursor.sp]; exact local_aligned entry)
  have left : s.mem.canRead s.sp 8 = true := by
    rw [cursor.sp]
    have grant := cursor.saved.grants 0 (by decide)
    change s.mem.canRead ((privateSP initial) + 0#64) 8 = true at grant
    simpa only [BitVec.add_zero] using grant
  have right : s.mem.canRead (s.sp + 8#64) 8 = true := by
    rw [cursor.sp]
    exact cursor.saved.grants 1 (by decide)
  have effect : (program initial.pc).evalInst instructions[109]! s = returnReady initial s := by
    change (program initial.pc).evalInst (.ldp .W64 false (.gpr 29) .lr (.PostIndex .sp 128)) s = _
    change (if !s.spAligned then _ else _) = _
    rw [aligned]
    change (if !(s.mem.canRead s.sp 8 && s.mem.canRead (s.sp+8#64) 8) then _ else _) = _
    rw [left,right]
    simp only [Bool.and_self,Bool.not_true,Bool.false_eq_true,if_false]
    have restoreSP : s.sp + 128#64 = initial.sp := by
      rw [cursor.sp]
      exact BitVec.sub_add_cancel _ _
    have pair := saved_words initial (k:=0) (by decide)
    have a : (spilled initial).read64 (privateSP initial) = initial.readReg64 (.gpr 29) := by
      have x := pair.1
      change (spilled initial).read64 ((privateSP initial) + 0#64) = _ at x
      simpa only [BitVec.add_zero] using x
    have b : (spilled initial).read64 ((privateSP initial) + 8#64) = continuation initial := pair.2
    change (((s.writeReg64 .sp (s.sp + 128#64)).writeReg64 (.gpr 29) (s.mem.read64 s.sp)).writeReg64 .lr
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
    have pc := site_edge initial.pc 109 110 4#64 (by decide)
    unfold returnReady
    exact congrArg (fun x : Address => (((s.writeReg64 .sp initial.sp).writeReg64 (.gpr 29)
      (initial.readReg64 (.gpr 29))).writeReg64 .lr (continuation initial)).setPC x) (cursor.pc.symm ▸ pc)
  have obs : observe s instructions[109]! = ⟨sitePC initial.pc 109, some ((privateSP initial), 16), none⟩ := by
    change (⟨s.pc, some (s.sp, 16), none⟩ : Access) = _
    rw [cursor.pc, cursor.sp]
  exact cursor.instruction entry effect obs

theorem finish {initial first : State} (entry : Entry initial enr)
    (cursor : AfterCursor initial 104 first) :
    ∃ t, Replay initial.pc (continuation initial) first (finishTrace initial) t ∧
      t.pc = continuation initial ∧ t.sp = initial.sp ∧ t.status = .Running ∧
      t.mem = first.mem ∧ t.readReg64 .x0 = first.readReg64 .x0 ∧ (∀ r : BitVec 5, 19 ≤ r.toNat → r.toNat ≤ 30 → t.readReg64 (.gpr r) = initial.readReg64 (.gpr r)) ∧ t.tpidrEl0 = first.tpidrEl0 ∧ t.symtab = first.symtab := by
  obtain ⟨prefixRun, restored⟩ := popBody entry cursor 5 (by decide)
  let mid := restoreBody initial first 5
  let prepared := returnReady initial mid
  let t := prepared.setPC (continuation initial)
  have c29 : AfterCursor initial 109 mid := restored
  have top := topPair entry c29
  have lastStep : (program initial.pc).evalInst instructions[110]! prepared = t := by
    rfl
  have last := retire_inside (u := prepared) entry 110 c29.saved.loaded cursor.live rfl lastStep
  refine ⟨t, prefixRun.append (top.append last), rfl, rfl, cursor.live, rfl, rfl, ?_, rfl, rfl⟩
  intro r lo hi
  have saved : r = 19#5 ∨ r = 20#5 ∨ r = 21#5 ∨ r = 22#5 ∨ r = 23#5 ∨ r = 24#5 ∨
      r = 25#5 ∨ r = 26#5 ∨ r = 27#5 ∨ r = 28#5 ∨ r = 29#5 ∨ r = 30#5 := by bv_omega
  rcases saved with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl

/-- The common epilogue reaches the actual RET with the original link restored. -/
theorem finish_at_ret {initial first : State} (entry : Entry initial enr)
    (cursor : AfterCursor initial 104 first) :
    ∃ ready events, Replay initial.pc (continuation initial) first events ready ∧
      ready.pc = sitePC initial.pc 110 ∧ ready.readReg64 .lr = continuation initial ∧
      ∃ final, Replay initial.pc (continuation initial) ready [marked initial 110] final ∧
        final.pc = continuation initial := by
  obtain ⟨pref,restored⟩ := popBody entry cursor 5 (by decide)
  let mid := restoreBody initial first 5
  let ready := returnReady initial mid
  have c29 : AfterCursor initial 109 mid := restored
  have top := topPair entry c29
  let final := ready.setPC (continuation initial)
  have effect : (program initial.pc).evalInst instructions[110]! ready = final := by rfl
  have last := retire_inside (u:=ready) entry 110 c29.saved.loaded cursor.live rfl effect
  refine ⟨ready,_,pref.append top,rfl,?_,final,?_,rfl⟩
  · rfl
  · simpa [marked,observe,ready,returnReady] using last

end Discv5.NodeAdd.ARM64
