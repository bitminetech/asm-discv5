import Proofs.Discv5RequestMessageARM64Data

namespace Discv5.RequestMessage.ARM64

open Arm64 Discv5.Baseline
open Discv5.Bucket.ARM64 (saveOrder savedBytes saved_length slot slot_second saved_pair loadPair load_offset
  load_last sp_aligned)
open Discv5.Model.NodeCount.ARM64 (writeAt write_other)

set_option Elab.async false
set_option maxRecDepth 5000
set_option maxHeartbeats 350000

theorem stack_output_word {s : State} {memory : Memory} (entry : Entry s)
    (frame : MemFrame s memory) (saved : ∀ a, (stack s).Contains a → memory.cells a = (spilled s).cells a)
    {k : Nat} (inside : k < 12) :
    let addr := slot (stack s).base k
    memory.canRead addr 8 = true ∧ memory.read64 addr = (spilled s).read64 addr := by
  let addr := slot (stack s).base k
  refine ⟨frame.read _ _ ?_, word_agrees ?_⟩
  · apply Discv5.Bucket.ARM64.read_from_byte_grants
    intro i hi
    unfold slot
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]
    exact entry.stackRead _ (by omega)
  · intro i hi
    unfold slot Memory.read8
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]
    rw [saved _ (Discv5.Bucket.ARM64.offset_in (stack_valid entry) (by change 8*k+i < 96; omega))]

structure AfterCursor (initial : State) (memory : Memory) (i : Site) (s : State) : Prop where
  pc : s.pc = sitePC initial.pc i
  live : s.status = .Running
  mem : s.mem = memory
  memoryFrame : MemFrame initial memory
  saved : ∀ a, (stack initial).Contains a → memory.cells a = (spilled initial).cells a
  sp : s.sp = (stack initial).base
  frame : CoreFrame initial s

theorem AfterCursor.instruction {initial s t : State} {i : Site} (entry : Entry initial)
    (cursor : AfterCursor initial memory i s) (effect : (program initial.pc).evalInst instructions[i.val]! s = t)
    (event : observe s instructions[i.val]! = e) :
    Replay initial.pc (returnPC initial) s [e] t := by
  have loaded := caller_live entry cursor.memoryFrame
  have step := retire_at entry i (cursor.mem.symm ▸ loaded) cursor.live cursor.pc effect
  rw [event] at step
  exact step

def restoreSite (n : Nat) : Site := ⟨(49 + n) % 56, Nat.mod_lt _ (by decide)⟩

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
  apply site_add
  unfold restoreSite
  change BitVec.ofNat 64 (4 * ((49 + n)%56)) + BitVec.ofNat 64 4 =
    BitVec.ofNat 64 (4 * ((49 + (n + 1))%56))
  rw [← BitVec.ofNat_add, Nat.mod_eq_of_lt (by omega : 49 + n < 56),
    Nat.mod_eq_of_lt (by omega : 49 + (n + 1) < 56)]
  congr 1

private theorem core_pair (s : State) (r q : BitVec 5) (v w pc : Address)
    (rScratch : clobbered r = true) (qScratch : clobbered q = true) :
    CoreFrame s (((s.writeReg64 (.gpr r) v).writeReg64 (.gpr q) w).setPC pc) := by
  refine ⟨rfl, ?_⟩
  intro i keep
  have apart (k : BitVec 5) (scratch : clobbered k = true) : i ≠ k := by
    intro same
    subst i
    rw [scratch] at keep
    contradiction
  exact (write_other (s.writeReg64 (.gpr r) v) q i w pc (apart q qScratch)).trans
    (write_other s r i v pc (apart r rScratch))

private theorem restore_core {initial first : State} (n : Nat) (inside : n < 5) :
    CoreFrame (restoreBody initial first n) (restoreBody initial first (n + 1)) := by
  have pair : ∃ a b : BitVec 5, saveOrder (5 - n) = (.gpr a, .gpr b) ∧ clobbered a = true ∧ clobbered b = true := by
    have options : n = 0 ∨ n = 1 ∨ n = 2 ∨ n = 3 ∨ n = 4 := by omega
    rcases options with rfl | rfl | rfl | rfl | rfl
    · exact ⟨27, 28, rfl, rfl, rfl⟩
    · exact ⟨25, 26, rfl, rfl, rfl⟩
    · exact ⟨23, 24, rfl, rfl, rfl⟩
    · exact ⟨21, 22, rfl, rfl, rfl⟩
    · exact ⟨19, 20, rfl, rfl, rfl⟩
  obtain ⟨a, b, eq, ha, hb⟩ := pair
  rw [restoreBody, eq]
  exact core_pair _ a b _ _ _ ha hb

private theorem restore_step {initial first : State} (entry : Entry initial) (n : Nat) (hn : n < 5)
    (cursor : AfterCursor initial memory (restoreSite n) (restoreBody initial first n)) :
    Replay initial.pc (returnPC initial) (restoreBody initial first n) [restoreEvent initial n]
      (restoreBody initial first (n + 1)) ∧ AfterCursor initial memory (restoreSite (n + 1)) (restoreBody initial first (n + 1)) := by
  let s := restoreBody initial first n
  let k := 5 - n
  have sp : s.sp = (stack initial).base := cursor.sp
  have km : k ≤ 5 := by omega
  have baseAddress : s.sp + BitVec.ofNat 64 (16 * k) = Discv5.Bucket.ARM64.slot (stack initial).base (2 * k) := by
    rw [sp, Discv5.Bucket.ARM64.slot, show 16 * k = 8 * (2 * k) by omega]
  have firstRead : s.mem.canRead (s.sp + BitVec.ofNat 64 (16 * k)) 8 = true := by
    rw [cursor.mem, baseAddress]
    exact (stack_output_word entry cursor.memoryFrame cursor.saved (by omega)).1
  have secondRead : s.mem.canRead (s.sp + BitVec.ofNat 64 (16 * k) + 8) 8 = true := by
    change s.mem.canRead (s.sp + BitVec.ofNat 64 (16 * k) + 8#64) 8 = true
    rw [cursor.mem, baseAddress, slot_second]
    exact (stack_output_word entry cursor.memoryFrame cursor.saved (by omega)).1
  have aligned : s.spAligned = true :=
    sp_aligned (by rw [sp]; exact stack_aligned entry)
  have effect : (program initial.pc).evalInst instructions[(restoreSite n).val]! s =
      restoreBody initial first (n + 1) := by
    rw [restore_encoding n hn, eval_shared, load_offset _ _ _ _ _ aligned firstRead secondRead]
    unfold loadPair
    rw [cursor.mem, baseAddress]
    change ((s.writeReg64 (saveOrder k).1 ((memory).read64 (Discv5.Bucket.ARM64.slot (stack initial).base (2 * k)))).writeReg64
      (saveOrder k).2 ((memory).read64 (Discv5.Bucket.ARM64.slot (stack initial).base (2 * k) + 8#64))).advancePC = _
    rw [slot_second]
    obtain ⟨a, b⟩ := saved_pair initial 6 (by decide) (k := k) (by omega)
    change (spilled initial).read64 (Discv5.Bucket.ARM64.slot (stack initial).base (2 * k)) = _ at a
    change (spilled initial).read64 (Discv5.Bucket.ARM64.slot (stack initial).base (2 * k + 1)) = _ at b
    rw [(stack_output_word entry cursor.memoryFrame cursor.saved (k := 2 * k) (by omega)).2,
      (stack_output_word entry cursor.memoryFrame cursor.saved (k := 2 * k + 1) (by omega)).2, a, b]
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
  have frame := restore_core (initial := initial) (first := first) n hn
  exact ⟨cursor.instruction entry effect obs,
    rfl, frame.live.trans cursor.live, stable.2.trans cursor.mem, cursor.memoryFrame, cursor.saved, stable.1.trans cursor.sp, cursor.frame.trans frame⟩

theorem popBody {initial first : State} (entry : Entry initial) (cursor : AfterCursor initial memory 49 first) (n : Nat)
    (within : n ≤ 5) :
    Replay initial.pc (returnPC initial) first (restoreTrace initial n) (restoreBody initial first n) ∧
      AfterCursor initial memory (restoreSite n) (restoreBody initial first n) := by
  induction n with
  | zero => exact ⟨.done _, cursor⟩
  | succ n ih =>
    obtain ⟨prefixRun, next⟩ := ih (by omega)
    obtain ⟨one, last⟩ := restore_step entry n (by omega) next
    exact ⟨prefixRun.append one, last⟩

def finishTrace (s : State) : List Access :=
  restoreTrace s 5 ++ [⟨sitePC s.pc 54, some ((stack s).base, 16), none⟩,
    ⟨sitePC s.pc 55, none, none⟩]

def returnReady (initial s : State) : State :=
  (((s.writeReg64 .sp initial.sp).writeReg64 (.gpr 29) (initial.readReg64 (.gpr 29))).writeReg64
    .lr (returnPC initial)).setPC (sitePC initial.pc 55)

private theorem topPair {initial s : State} (entry : Entry initial) (cursor : AfterCursor initial memory 54 s) :
    Replay initial.pc (returnPC initial) s [⟨sitePC initial.pc 54, some ((stack initial).base, 16), none⟩]
      (returnReady initial s) := by
  have aligned : s.spAligned = true := sp_aligned (by rw [cursor.sp]; exact stack_aligned entry)
  have left : s.mem.canRead s.sp 8 = true := by
    rw [cursor.mem, cursor.sp]
    have grant := (stack_output_word entry cursor.memoryFrame cursor.saved (k := 0) (by decide)).1
    change (memory).canRead ((stack initial).base + 0#64) 8 = true at grant
    simpa only [BitVec.add_zero] using grant
  have right : s.mem.canRead (s.sp + 8) 8 = true := by
    rw [cursor.mem, cursor.sp]
    exact (stack_output_word entry cursor.memoryFrame cursor.saved (k := 1) (by decide)).1
  have effect : (program initial.pc).evalInst instructions[54]! s = returnReady initial s := by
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
    have b : (spilled initial).read64 ((stack initial).base + 8#64) = returnPC initial := pair.2
    change (((s.writeReg64 .sp (s.sp + 96#64)).writeReg64 (.gpr 29) (s.mem.read64 s.sp)).writeReg64 .lr
      (s.mem.read64 (s.sp + 8#64))).advancePC = _
    have sa := (stack_output_word entry cursor.memoryFrame cursor.saved (k := 0) (by decide)).2
    have sb := (stack_output_word entry cursor.memoryFrame cursor.saved (k := 1) (by decide)).2
    change (memory).read64 ((stack initial).base + 0#64) =
      (spilled initial).read64 ((stack initial).base + 0#64) at sa
    rw [BitVec.add_zero] at sa
    change (memory).read64 ((stack initial).base + 8#64) =
      (spilled initial).read64 ((stack initial).base + 8#64) at sb
    rw [restoreSP, cursor.mem, cursor.sp, sa, sb, a, b]
    change _ = _
    have pc := site_add initial.pc 54 55 4#64 rfl
    unfold returnReady
    exact congrArg (fun x : Address => (((s.writeReg64 .sp initial.sp).writeReg64 (.gpr 29)
      (initial.readReg64 (.gpr 29))).writeReg64 .lr (returnPC initial)).setPC x) (cursor.pc.symm ▸ pc)
  have obs : observe s instructions[54]! = ⟨sitePC initial.pc 54, some ((stack initial).base, 16), none⟩ := by
    change (⟨s.pc, some (s.sp, 16), none⟩ : Access) = _
    rw [cursor.pc, cursor.sp]
  exact cursor.instruction entry effect obs

structure Restored (s t : State) (memory : Memory) : Prop where
  returnPC : t.pc = ARM64.returnPC s
  stack : t.sp = s.sp
  contents : t.mem = memory
  live : t.status = .Running
  preserved : CoreFrame s t
  registers : Nonvolatile s t

theorem finish {initial first : State} (entry : Entry initial) (cursor : AfterCursor initial memory 49 first) :
    ∃ t, Replay initial.pc (returnPC initial) first (finishTrace initial) t ∧ Restored initial t memory ∧
      t.readReg64 .x0 = first.readReg64 .x0 := by
  obtain ⟨pops, c54⟩ := popBody entry cursor 5 (by decide)
  let mid := restoreBody initial first 5
  let prepared := returnReady initial mid
  let t := prepared.setPC (returnPC initial)
  have c54' : AfterCursor initial memory 54 mid := c54
  have top := topPair entry c54'
  have loaded : ImageLoaded initial.pc prepared.mem := by
    have contents : prepared.mem = memory := c54'.mem
    rw [contents]
    exact caller_live entry c54'.memoryFrame
  have lr : prepared.readReg64 .lr = returnPC initial := rfl
  have lastStep : (program initial.pc).evalInst instructions[55]! prepared = t := by
    change prepared.setPC (prepared.readReg64 .lr) = _
    rw [lr]
  have last := retire_at entry 55 loaded cursor.live rfl lastStep
  have prepFrame : CoreFrame mid prepared := by
    refine ⟨rfl, ?_⟩
    intro r keep
    have apart (k : BitVec 5) (scratch : clobbered k = true) : r ≠ k := by
      intro same
      subst r
      rw [scratch] at keep
      contradiction
    exact (write_other _ 30 r _ _ (apart 30 rfl)).trans (write_other _ 29 r _ _ (apart 29 rfl))
  refine ⟨t, pops.append (top.append last), ⟨rfl, rfl, c54'.mem, cursor.live,
    c54'.frame.trans (prepFrame.trans (core_pc prepared _)), ?_⟩, rfl⟩
  intro i low high
  have n : i.toNat = 19 ∨ i.toNat = 20 ∨ i.toNat = 21 ∨ i.toNat = 22 ∨ i.toNat = 23 ∨
    i.toNat = 24 ∨ i.toNat = 25 ∨ i.toNat = 26 ∨ i.toNat = 27 ∨ i.toNat = 28 ∨
    i.toNat = 29 ∨ i.toNat = 30 := by omega
  rcases n with value | value | value | value | value | value | value | value | value | value | value | value
  · have eq : i = 19#5 := BitVec.eq_of_toNat_eq value
    rw [eq]
    rfl
  · have eq : i = 20#5 := BitVec.eq_of_toNat_eq value
    rw [eq]
    rfl
  · have eq : i = 21#5 := BitVec.eq_of_toNat_eq value
    rw [eq]
    rfl
  · have eq : i = 22#5 := BitVec.eq_of_toNat_eq value
    rw [eq]
    rfl
  · have eq : i = 23#5 := BitVec.eq_of_toNat_eq value
    rw [eq]
    rfl
  · have eq : i = 24#5 := BitVec.eq_of_toNat_eq value
    rw [eq]
    rfl
  · have eq : i = 25#5 := BitVec.eq_of_toNat_eq value
    rw [eq]
    rfl
  · have eq : i = 26#5 := BitVec.eq_of_toNat_eq value
    rw [eq]
    rfl
  · have eq : i = 27#5 := BitVec.eq_of_toNat_eq value
    rw [eq]
    rfl
  · have eq : i = 28#5 := BitVec.eq_of_toNat_eq value
    rw [eq]
    rfl
  · have eq : i = 29#5 := BitVec.eq_of_toNat_eq value
    rw [eq]
    rfl
  · have eq : i = 30#5 := BitVec.eq_of_toNat_eq value
    rw [eq]
    rfl

end Discv5.RequestMessage.ARM64
