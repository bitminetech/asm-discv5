import Proofs.Discv5CopyARM64
import Proofs.Discv5CopyARM64Memory

namespace Discv5.Copy.ARM64

open Arm64
open Discv5.Zero.ARM64 (allPerm_split)

theorem replay_append {base continuation : Addr} {s t u : State} {head tail : List Observation}
    (first : Replay base continuation s head t) (second : Replay base continuation t tail u) :
    Replay base continuation s (head ++ tail) u := by
  induction first with
  | done => exact second
  | next running internal fetch _ ih => exact .next running internal fetch (ih second)

private theorem retire_at {base continuation : Addr} {s next : State} {i : Fin 12}
    (live : Live base continuation s) (pc : s.pc = base + BitVec.ofNat 64 (4 * i.val))
    (evaluated : (program base).evalInst instructions[i.val]! s = next) :
    Replay base continuation s [observe s instructions[i.val]!] next := by
  have internal : s.pc ≠ continuation := by
    intro same
    exact live.returnSeparate ⟨4 * i.val, by have hi := i.isLt; omega, same.symm.trans pc⟩
  rw [← evaluated]
  exact .next live.running internal (by rw [pc]; exact image_fetch live.image i) (.done _)

private theorem live_same {base continuation : Addr} {s next : State}
    (live : Live base continuation s) (mem : next.mem = s.mem)
    (running : next.status = s.status) : Live base continuation next :=
  ⟨mem.symm ▸ live.image, running.trans live.running, live.returnSeparate⟩

@[simp] theorem kept_pc (s : State) (pc : Addr) : kept (s.setPC pc) = kept s := rfl
@[simp] theorem kept_advance (s : State) : kept s.advancePC = kept s := rfl
@[simp] theorem kept_flags (s : State) (flags : PState) : kept (s.setPState flags) = kept s := rfl
@[simp] theorem kept_mem (s : State) (mem : Arm64.Memory) : kept (s.setMem mem) = kept s := rfl

private theorem kept_reg (s : State) (i : BitVec 5) (value : Addr)
    (scratch : i = 0#5 ∨ i = 1#5 ∨ i = 2#5 ∨ i = 3#5) :
    kept (s.writeReg64 (.gpr i) value) = kept s := by
  have notZR : (i == 31#5) = false := by rcases scratch with rfl | rfl | rfl | rfl <;> rfl
  simp only [kept, State.writeReg64, notZR, Bool.false_eq_true, if_false]
  congr
  funext j
  by_cases masked : j = 0#5 ∨ j = 1#5 ∨ j = 2#5 ∨ j = 3#5
  · simp [masked]
  · have different : j ≠ i := fun eq => masked (eq.symm ▸ scratch)
    simp [masked, RegFile.read, RegFile.write, different]

@[simp] private theorem kept_x0 (s : State) (value : Addr) :
    kept (s.writeReg64 .x0 value) = kept s := kept_reg s 0 value (.inl rfl)

@[simp] private theorem kept_x1 (s : State) (value : Addr) :
    kept (s.writeReg64 .x1 value) = kept s := kept_reg s 1 value (.inr (.inl rfl))

theorem kept_link {s t : State} (same : kept t = kept s) : t.readReg64 .lr = s.readReg64 .lr :=
  congrArg (fun u => u.readReg64 .lr) same

theorem kept_status {s t : State} (same : kept t = kept s) : t.status = s.status :=
  congrArg (fun u => u.status) same

@[simp] private theorem kept_x2 (s : State) (value : Addr) :
    kept (s.writeReg64 .x2 value) = kept s := kept_reg s 2 value (.inr (.inr (.inl rfl)))

@[simp] private theorem kept_x3 (s : State) (value : Addr) :
    kept (s.writeReg64 .x3 value) = kept s := kept_reg s 3 value (.inr (.inr (.inr rfl)))

def loadedWord (s : State) : State :=
  ((s.writeReg64 .x1 (s.readReg64 .x1 + 8)).writeReg .W64 .x3 (s.mem.read64 (s.readReg64 .x1))).advancePC

def loadedByte (s : State) : State :=
  ((s.writeReg64 .x1 (s.readReg64 .x1 + 1)).writeReg .W32 .x3
    ((s.mem.read8 (s.readReg64 .x1)).zeroExtend 64)).advancePC

def stored (s : State) (width : Addr) (mem : Memory) : State :=
  ((s.setMem mem).writeReg64 .x0 (s.readReg64 .x0 + width)).advancePC

def consumed (width : Addr) (s : State) : State :=
  (s.writeReg64 .x2 (s.readReg64 .x2 - width)).advancePC

def afterWord (base : Addr) (s : State) : State :=
  let mid := loadedWord ((compared s).setPC (base + 8))
  let mem := s.mem.writeBytes (s.readReg64 .x0) (readBytes s.mem (s.readReg64 .x1) 8)
  (consumed 8 (stored mid 8 mem)).setPC base

def afterByte (base : Addr) (s : State) : State :=
  let mid := loadedByte s.advancePC
  let mem := s.mem.writeBytes (s.readReg64 .x0) (readBytes s.mem (s.readReg64 .x1) 1)
  (consumed 1 (stored mid 1 mem)).setPC (base + 24)

private theorem cursorAfter {base continuation : Addr} {s next : State} {k n : Nat}
    (entry : Cursor base continuation s (k + n))
    (count : (next.readReg64 .x2).toNat = n)
    (dst : next.readReg64 .x0 = s.readReg64 .x0 + BitVec.ofNat 64 k)
    (src : next.readReg64 .x1 = s.readReg64 .x1 + BitVec.ofNat 64 k)
    (mem : next.mem = s.mem.writeBytes (s.readReg64 .x0) (readBytes s.mem (s.readReg64 .x1) k))
    (running : next.status = s.status) : Cursor base continuation next n := by
  have writePermission := entry.writable
  have readPermission := entry.readable
  unfold Memory.canWrite at writePermission
  rw [allPerm_split] at writePermission
  rw [canRead_split] at readPermission
  have code : ImageLoaded base next.mem := by
    rw [mem]
    apply writeBytes_image _ entry.live.image
    intro a inside written
    rw [readBytes_length] at written
    exact entry.codeSeparate _ inside (written.prefix (by omega))
  refine ⟨⟨code, running.trans entry.live.running, entry.live.returnSeparate⟩, count, ?_, ?_, ?_, ?_⟩
  · rw [dst, mem]
    unfold Memory.canWrite
    rw [writeBytes_allPerm]
    exact (Bool.and_eq_true_iff.mp writePermission).2
  · rw [src, mem]
    rw [writeBytes_readable]
    · exact (Bool.and_eq_true_iff.mp readPermission).2
    · intro a input output
      rw [readBytes_length] at output
      apply entry.buffersSeparate a (Discv5.Zero.ARM64.Within.suffix input)
      exact output.prefix (by omega)
  · rw [dst]
    exact fun a inside write => entry.codeSeparate a inside (Discv5.Zero.ARM64.Within.suffix write)
  · rw [dst, src]
    exact fun a read write => entry.buffersSeparate a (Discv5.Zero.ARM64.Within.suffix read)
      (Discv5.Zero.ARM64.Within.suffix write)

set_option maxHeartbeats 2500000 in
theorem wordRound {base continuation : Addr} {s : State} {n : Nat}
    (entry : Cursor base continuation s (8 + n)) (pc : s.pc = base) :
    let q := afterWord base s
    Replay base continuation s (wordSites base (s.readReg64 .x0) (s.readReg64 .x1)) q ∧
      Cursor base continuation q n ∧ kept q = kept s := by
  let t := compared s
  let u := t.setPC (base + 8)
  let v := loadedWord u
  let w := stored v 8 (s.mem.writeBytes (s.readReg64 .x0) (readBytes s.mem (s.readReg64 .x1) 8))
  let x := consumed 8 w
  let q := x.setPC base
  have ge : 8 ≤ s.readReg64 .x2 := by
    change 8 ≤ (s.readReg64 .x2).toNat
    have original := entry.count
    omega
  have tPC : t.pc = base + 4 := by change s.pc + 4 = _; rw [pc]
  have vPC : v.pc = base + 12 := by change base + 8 + 4 = _; rw [BitVec.add_assoc]; rfl
  have wPC : w.pc = base + 16 := by change v.pc + 4 = _; rw [vPC, BitVec.add_assoc]; rfl
  have xPC : x.pc = base + 20 := by change w.pc + 4 = _; rw [wPC, BitVec.add_assoc]; rfl
  have reads := entry.readable
  have writes := entry.writable
  unfold Memory.canWrite at writes
  rw [allPerm_split] at writes
  rw [canRead_split] at reads
  have count : (q.readReg64 .x2).toNat = n := by
    change ((s.readReg64 .x2) - 8).toNat = n
    rw [BitVec.toNat_sub_of_le ge]
    change (s.readReg64 .x2).toNat - 8 = n
    have original := entry.count
    omega
  have next : Cursor base continuation q n :=
    cursorAfter entry count rfl rfl rfl rfl
  have c0 := retire_at (i := 0) entry.live (by simpa using pc) (next := t) (compare_effect base s)
  have c1 := retire_at (i := 1) (live_same entry.live (s := s) (next := t) rfl rfl) tPC
    (next := u) (by
      change (program base).evalInst branchToBytes (compared s) = _
      rw [branchWord_effect, if_neg (BitVec.not_lt.mpr ge), pc])
  have c2 := retire_at (i := 2) (live_same entry.live (s := s) (next := u) rfl rfl) rfl
    (next := v) (loadWord_effect base u (Bool.and_eq_true_iff.mp reads).1)
  have c3 := retire_at (i := 3) (live_same entry.live (s := s) (next := v) rfl rfl) vPC
    (next := w) (by
      change (program base).evalInst storeWord v = w
      rw [storeWord_effect base v (Bool.and_eq_true_iff.mp writes).1]
      change stored v 8 (s.mem.write64 (s.readReg64 .x0) (s.mem.read64 (s.readReg64 .x1))) = w
      rw [copy_word])
  have wLive : Live base continuation w := ⟨next.live.image, next.live.running, next.live.returnSeparate⟩
  have c4 := retire_at (i := 4) wLive wPC (next := x) (subEight_effect base w)
  have c5 := retire_at (i := 5) (live_same wLive (s := w) (next := x) rfl rfl) xPC
    (next := q) (by
      change (program base).evalInst wordBack x = q
      rw [wordBack_effect, xPC, BitVec.add_sub_cancel])
  change Replay base continuation s [observe s instructions[0]!] t at c0
  change Replay base continuation t [observe t instructions[1]!] u at c1
  change Replay base continuation u [observe u instructions[2]!] v at c2
  change Replay base continuation v [observe v instructions[3]!] w at c3
  change Replay base continuation w [observe w instructions[4]!] x at c4
  change Replay base continuation x [observe x instructions[5]!] q at c5
  have h0 : observe s instructions[0]! = ⟨base, compare, none, none⟩ := by change Observation.mk s.pc compare none none = _; rw [pc]
  have h1 : observe t instructions[1]! = ⟨base + 4, branchToBytes, none, none⟩ := by change Observation.mk t.pc branchToBytes none none = _; rw [tPC]
  have h2 : observe u instructions[2]! = ⟨base + 8, loadWord, some (s.readReg64 .x1, 8), none⟩ := rfl
  have h3 : observe v instructions[3]! = ⟨base + 12, storeWord, none, some (s.readReg64 .x0, 8)⟩ := by
    change Observation.mk v.pc storeWord none (some (s.readReg64 .x0, 8)) = _
    rw [vPC]
  have h4 : observe w instructions[4]! = ⟨base + 16, subEight, none, none⟩ := by change Observation.mk w.pc subEight none none = _; rw [wPC]
  have h5 : observe x instructions[5]! = ⟨base + 20, wordBack, none, none⟩ := by change Observation.mk x.pc wordBack none none = _; rw [xPC]
  refine ⟨?_, next, ?_⟩
  · simpa only [wordSites, h0, h1, h2, h3, h4, h5, List.singleton_append] using
      replay_append c0 (replay_append c1 (replay_append c2 (replay_append c3 (replay_append c4 c5))))
  · simp [afterWord, consumed, stored, loadedWord, compared, State.writeReg]

theorem wordFinish {base continuation : Addr} {s : State} {n : Nat}
    (entry : Cursor base continuation s n) (pc : s.pc = base) (small : n < 8) :
    let u := (compared s).setPC (base + 24)
    Replay base continuation s (wordTrace base (s.readReg64 .x0) (s.readReg64 .x1) 0) u ∧
      Cursor base continuation u n ∧ kept u = kept s := by
  let t := compared s
  let u := t.setPC (base + 24)
  have lt : s.readReg64 .x2 < 8 := by
    change (s.readReg64 .x2).toNat < 8
    rwa [entry.count]
  have tPC : t.pc = base + 4 := by change s.pc + 4 = _; rw [pc]
  have c0 := retire_at (i := 0) entry.live (by simpa using pc) (next := t) (compare_effect base s)
  have c1 := retire_at (i := 1) (live_same entry.live (s := s) (next := t) rfl rfl) tPC
    (next := u) (by
      change (program base).evalInst branchToBytes (compared s) = _
      rw [branchWord_effect, if_pos lt, pc])
  change Replay base continuation s [observe s instructions[0]!] t at c0
  change Replay base continuation t [observe t instructions[1]!] u at c1
  have h0 : observe s instructions[0]! = ⟨base, compare, none, none⟩ := by change Observation.mk s.pc compare none none = _; rw [pc]
  have h1 : observe t instructions[1]! = ⟨base + 4, branchToBytes, none, none⟩ := by change Observation.mk t.pc branchToBytes none none = _; rw [tPC]
  exact ⟨by simpa only [wordTrace, h0, h1, List.singleton_append] using replay_append c0 c1,
    ⟨live_same entry.live rfl rfl, entry.count, entry.writable, entry.readable, entry.codeSeparate, entry.buffersSeparate⟩,
    by simp [compared]⟩

set_option maxHeartbeats 1800000 in
theorem byteRound {base continuation : Addr} {s : State} {n : Nat}
    (entry : Cursor base continuation s (1 + n)) (pc : s.pc = base + 24) :
    let q := afterByte base s
    Replay base continuation s (byteSites base (s.readReg64 .x0) (s.readReg64 .x1)) q ∧
      Cursor base continuation q n ∧ kept q = kept s := by
  let t := s.advancePC
  let u := loadedByte t
  let v := stored u 1 (s.mem.writeBytes (s.readReg64 .x0) (readBytes s.mem (s.readReg64 .x1) 1))
  let w := consumed 1 v
  let q := w.setPC (base + 24)
  have positive : 1 ≤ s.readReg64 .x2 := by
    change 1 ≤ (s.readReg64 .x2).toNat
    have original := entry.count
    omega
  have nonzero : s.readReg64 .x2 ≠ 0 := by intro zero; rw [zero] at positive; contradiction
  have tPC : t.pc = base + 28 := by change s.pc + 4 = _; rw [pc, BitVec.add_assoc]; rfl
  have uPC : u.pc = base + 32 := by change t.pc + 4 = _; rw [tPC, BitVec.add_assoc]; rfl
  have vPC : v.pc = base + 36 := by change u.pc + 4 = _; rw [uPC, BitVec.add_assoc]; rfl
  have wPC : w.pc = base + 40 := by change v.pc + 4 = _; rw [vPC, BitVec.add_assoc]; rfl
  have reads := entry.readable
  have writes := entry.writable
  unfold Memory.canWrite at writes
  rw [allPerm_split] at writes
  rw [canRead_split] at reads
  have count : (q.readReg64 .x2).toNat = n := by
    change ((s.readReg64 .x2) - 1).toNat = n
    rw [BitVec.toNat_sub_of_le positive]
    change (s.readReg64 .x2).toNat - 1 = n
    have original := entry.count
    omega
  have next : Cursor base continuation q n := cursorAfter entry count rfl rfl rfl rfl
  have c0 := retire_at (i := 6) entry.live pc (next := t) (by
    change (program base).evalInst branchToRet s = _
    rw [branchByte_effect, if_neg nonzero])
  have c1 := retire_at (i := 7) (live_same entry.live (s := s) (next := t) rfl rfl) tPC
    (next := u) (loadByte_effect base t (Bool.and_eq_true_iff.mp reads).1)
  have c2 := retire_at (i := 8) (live_same entry.live (s := s) (next := u) rfl rfl) uPC
    (next := v) (by
      change (program base).evalInst storeByte u = v
      rw [storeByte_effect base u (Bool.and_eq_true_iff.mp writes).1]
      change stored u 1 (s.mem.write8 (s.readReg64 .x0)
        (((((s.mem.read8 (s.readReg64 .x1)).zeroExtend 64).truncate 32).zeroExtend 64).truncate 8)) = v
      have trunc : ((((s.mem.read8 (s.readReg64 .x1)).zeroExtend 64).truncate 32).zeroExtend 64).truncate 8 =
          s.mem.read8 (s.readReg64 .x1) := by apply BitVec.eq_of_toNat_eq; simp
      rw [trunc]
      rfl)
  have vLive : Live base continuation v := ⟨next.live.image, next.live.running, next.live.returnSeparate⟩
  have c3 := retire_at (i := 9) vLive vPC (next := w) (subOne_effect base v)
  have c4 := retire_at (i := 10) (live_same vLive (s := v) (next := w) rfl rfl) wPC
    (next := q) (by
      change (program base).evalInst byteBack w = q
      rw [byteBack_effect, wPC, BitVec.sub_eq_add_neg, BitVec.add_assoc]
      rfl)
  change Replay base continuation s [observe s instructions[6]!] t at c0
  change Replay base continuation t [observe t instructions[7]!] u at c1
  change Replay base continuation u [observe u instructions[8]!] v at c2
  change Replay base continuation v [observe v instructions[9]!] w at c3
  change Replay base continuation w [observe w instructions[10]!] q at c4
  have h0 : observe s instructions[6]! = ⟨base + 24, branchToRet, none, none⟩ := by change Observation.mk s.pc branchToRet none none = _; rw [pc]
  have h1 : observe t instructions[7]! = ⟨base + 28, loadByte, some (s.readReg64 .x1, 1), none⟩ := by
    change Observation.mk t.pc loadByte (some (s.readReg64 .x1, 1)) none = _
    rw [tPC]
  have h2 : observe u instructions[8]! = ⟨base + 32, storeByte, none, some (s.readReg64 .x0, 1)⟩ := by
    change Observation.mk u.pc storeByte none (some (s.readReg64 .x0, 1)) = _
    rw [uPC]
  have h3 : observe v instructions[9]! = ⟨base + 36, subOne, none, none⟩ := by change Observation.mk v.pc subOne none none = _; rw [vPC]
  have h4 : observe w instructions[10]! = ⟨base + 40, byteBack, none, none⟩ := by change Observation.mk w.pc byteBack none none = _; rw [wPC]
  refine ⟨?_, next, ?_⟩
  · simpa only [byteSites, h0, h1, h2, h3, h4, List.singleton_append] using
      replay_append c0 (replay_append c1 (replay_append c2 (replay_append c3 c4)))
  · simp [afterByte, consumed, stored, loadedByte, State.writeReg]

theorem byteFinish {base continuation : Addr} {s : State}
    (entry : Cursor base continuation s 0) (pc : s.pc = base + 24) :
    let q := (s.setPC (base + 44)).setPC (s.readReg64 .lr)
    Replay base continuation s (byteTrace base (s.readReg64 .x0) (s.readReg64 .x1) 0) q ∧
      kept q = kept s := by
  let t := s.setPC (base + 44)
  let q := t.setPC (s.readReg64 .lr)
  have zero : s.readReg64 .x2 = 0 := BitVec.eq_of_toNat_eq entry.count
  have c0 := retire_at (i := 6) entry.live pc (next := t) (by
    change (program base).evalInst branchToRet s = _
    rw [branchByte_effect, if_pos zero, pc, BitVec.add_assoc]
    rfl)
  have c1 := retire_at (i := 11) (live_same entry.live rfl rfl)
    (s := t) (show t.pc = base + 44 from rfl) (next := q)
    (by exact ret_effect base t)
  change Replay base continuation s [observe s instructions[6]!] t at c0
  change Replay base continuation t [observe t instructions[11]!] q at c1
  have h0 : observe s instructions[6]! = ⟨base + 24, branchToRet, none, none⟩ := by change Observation.mk s.pc branchToRet none none = _; rw [pc]
  refine ⟨?_, by simp⟩
  simpa only [byteTrace, h0, List.singleton_append] using replay_append c0 c1

private theorem copy_append (m : Memory) (dst src : Addr) (k n : Nat)
    (disjoint : ∀ a, Within src (k + n) a → ¬ Within dst (k + n) a) :
    let moved := m.writeBytes dst (readBytes m src k)
    moved.writeBytes (dst + BitVec.ofNat 64 k) (readBytes moved (src + BitVec.ofNat 64 k) n) =
      m.writeBytes dst (readBytes m src (k + n)) := by
  dsimp
  rw [readBytes_outside, readBytes_append, writeBytes_append, readBytes_length]
  intro a readable touched
  rw [readBytes_length] at touched
  exact disjoint a (Discv5.Zero.ARM64.Within.suffix readable) (touched.prefix (by omega))

private theorem copy_prefix {base continuation : Addr} {s : State} {n k : Nat}
    (entry : Cursor base continuation s n) (bound : k ≤ n) :
    ∀ a, Within (s.readReg64 .x1) k a → ¬ Within (s.readReg64 .x0) k a :=
  fun a r w => entry.buffersSeparate a (r.prefix bound) (w.prefix bound)

theorem wordLoop {base continuation : Addr} {s : State} (q r : Nat)
    (entry : Cursor base continuation s (8 * q + r)) (pc : s.pc = base) (small : r < 8) :
    ∃ t, Replay base continuation s (wordTrace base (s.readReg64 .x0) (s.readReg64 .x1) q) t ∧
      Cursor base continuation t r ∧ t.pc = base + 24 ∧ kept t = kept s ∧
      t.mem = s.mem.writeBytes (s.readReg64 .x0) (readBytes s.mem (s.readReg64 .x1) (8 * q)) ∧
      t.readReg64 .x0 = s.readReg64 .x0 + BitVec.ofNat 64 (8 * q) ∧
      t.readReg64 .x1 = s.readReg64 .x1 + BitVec.ofNat 64 (8 * q) := by
  induction q generalizing s with
  | zero =>
    have entry' : Cursor base continuation s r := by simpa using entry
    obtain ⟨trace, cursor, room⟩ := wordFinish entry' pc small
    exact ⟨_, trace, cursor, rfl, room, rfl, by rw [show BitVec.ofNat 64 (8 * 0) = 0#64 from rfl, BitVec.add_zero]; rfl,
      by rw [show BitVec.ofNat 64 (8 * 0) = 0#64 from rfl, BitVec.add_zero]; rfl⟩
  | succ q ih =>
    have entry' : Cursor base continuation s (8 + (8 * q + r)) := by
      rwa [show 8 + (8 * q + r) = 8 * (q + 1) + r by omega]
    obtain ⟨round, cursor, stable⟩ := wordRound entry' pc
    obtain ⟨t, tail, remaining, exitPC, frame, finalMem, finalDst, finalSrc⟩ := ih cursor rfl
    let mid := afterWord base s
    have dst : mid.readReg64 .x0 = s.readReg64 .x0 + 8 := rfl
    have src : mid.readReg64 .x1 = s.readReg64 .x1 + 8 := rfl
    have mem : mid.mem = s.mem.writeBytes (s.readReg64 .x0) (readBytes s.mem (s.readReg64 .x1) 8) := rfl
    refine ⟨t, ?_, remaining, exitPC, frame.trans stable, ?_, ?_, ?_⟩
    · rw [wordTrace, ← dst, ← src]
      exact replay_append round tail
    · rw [finalMem, dst, src, mem, show 8 * (q + 1) = 8 + 8 * q by omega]
      exact copy_append _ _ _ _ _ (copy_prefix entry (by omega))
    · rw [finalDst, dst, show 8 * (q + 1) = 8 + 8 * q by omega, BitVec.ofNat_add, BitVec.add_assoc]
      rfl
    · rw [finalSrc, src, show 8 * (q + 1) = 8 + 8 * q by omega, BitVec.ofNat_add, BitVec.add_assoc]
      rfl

theorem byteLoop {base continuation : Addr} {s : State} (n : Nat)
    (entry : Cursor base continuation s n) (pc : s.pc = base + 24) :
    ∃ t, Replay base continuation s (byteTrace base (s.readReg64 .x0) (s.readReg64 .x1) n) t ∧
      t.pc = s.readReg64 .lr ∧ kept t = kept s ∧
      t.mem = s.mem.writeBytes (s.readReg64 .x0) (readBytes s.mem (s.readReg64 .x1) n) ∧
      t.readReg64 .x0 = s.readReg64 .x0 + BitVec.ofNat 64 n := by
  induction n generalizing s with
  | zero =>
    obtain ⟨trace, room⟩ := byteFinish entry pc
    exact ⟨_, trace, rfl, room, rfl, by rw [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero]; rfl⟩
  | succ n ih =>
    have entry' : Cursor base continuation s (1 + n) := by rwa [Nat.add_comm]
    obtain ⟨round, cursor, stable⟩ := byteRound entry' pc
    obtain ⟨t, tail, exitPC, frame, finalMem, finalDst⟩ := ih cursor rfl
    let mid := afterByte base s
    have dst : mid.readReg64 .x0 = s.readReg64 .x0 + 1 := rfl
    have src : mid.readReg64 .x1 = s.readReg64 .x1 + 1 := rfl
    have mem : mid.mem = s.mem.writeBytes (s.readReg64 .x0) (readBytes s.mem (s.readReg64 .x1) 1) := rfl
    refine ⟨t, ?_, exitPC.trans (kept_link stable), frame.trans stable, ?_, ?_⟩
    · rw [byteTrace, ← dst, ← src]
      exact replay_append round tail
    · rw [finalMem, dst, src, mem, ← Nat.add_comm 1 n]
      exact copy_append _ _ _ _ _ entry'.buffersSeparate
    · rw [finalDst, dst, ← Nat.add_comm 1 n, BitVec.ofNat_add, BitVec.add_assoc]
      rfl

theorem wholeCall {base continuation : Addr} {s : State} {n : Nat}
    (entry : Cursor base continuation s n) (pc : s.pc = base) :
    ∃ t, Replay base continuation s (callTrace base (s.readReg64 .x0) (s.readReg64 .x1) n) t ∧
      t.pc = s.readReg64 .lr ∧ kept t = kept s ∧
      t.mem = s.mem.writeBytes (s.readReg64 .x0) (readBytes s.mem (s.readReg64 .x1) n) ∧
      t.readReg64 .x0 = s.readReg64 .x0 + BitVec.ofNat 64 n := by
  have split : 8 * (n / 8) + n % 8 = n := by omega
  have entry' : Cursor base continuation s (8 * (n / 8) + n % 8) := by rwa [split]
  obtain ⟨u, words, cursor, upc, uframe, umem, udst, usrc⟩ :=
    wordLoop (n / 8) (n % 8) entry' pc (by omega)
  obtain ⟨t, bytes, retPC, frame, finalMem, finalDst⟩ := byteLoop (n % 8) cursor upc
  refine ⟨t, ?_, retPC.trans (kept_link uframe), frame.trans uframe, ?_, ?_⟩
  · rw [callTrace, ← udst, ← usrc]
    exact replay_append words bytes
  · rw [finalMem, umem, udst, usrc, ← split]
    simp only [split]
    exact (copy_append _ _ _ _ _ entry'.buffersSeparate).trans
      (congrArg (s.mem.writeBytes (s.readReg64 .x0)) (congrArg (readBytes s.mem (s.readReg64 .x1)) split))
  · rw [finalDst, udst, BitVec.add_assoc, ← BitVec.ofNat_add, split]

theorem callTrace_length (base dst src : Addr) (n : Nat) :
    (callTrace base dst src n).length = 6 * (n / 8) + 5 * (n % 8) + 4 := by
  have words (q : Nat) (d p : Addr) : (wordTrace base d p q).length = 6 * q + 2 := by
    induction q generalizing d p with
    | zero => rfl
    | succ q ih => simp [wordTrace, wordSites, ih]; omega
  have bytes (r : Nat) (d p : Addr) : (byteTrace base d p r).length = 5 * r + 2 := by
    induction r generalizing d p with
    | zero => rfl
    | succ r ih => simp [byteTrace, byteSites, ih]; omega
  simp only [callTrace, List.length_append, words, bytes]
  omega

end Discv5.Copy.ARM64
