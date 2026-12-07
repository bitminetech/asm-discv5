import Proofs.Discv5ZeroARM64
import Proofs.Discv5ZeroARM64Memory

namespace Discv5.Zero.ARM64

open Arm64

theorem replay_append {base continuation : Addr} {s t u : State} {head tail : List Observation}
    (first : Replay base continuation s head t) (second : Replay base continuation t tail u) :
    Replay base continuation s (head ++ tail) u := by
  induction first with
  | done => exact second
  | next running internal fetch _ ih => exact .next running internal fetch (ih second)

private theorem retire_at {base continuation : Addr} {s next : State} {i : Fin 10}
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

def wordStored (s : State) : State :=
  ((s.setMem (fill s.mem (s.readReg64 .x0) 8)).writeReg64 .x0 (s.readReg64 .x0 + 8)).advancePC

def byteStored (s : State) : State :=
  ((s.setMem (s.mem.write8 (s.readReg64 .x0) 0)).writeReg64 .x0 (s.readReg64 .x0 + 1)).advancePC

def consumed (width : Addr) (s : State) : State :=
  (s.writeReg64 .x1 (s.readReg64 .x1 - width)).advancePC

@[simp] theorem kept_pc (s : State) (pc : Addr) : kept (s.setPC pc) = kept s := rfl
@[simp] theorem kept_advance (s : State) : kept s.advancePC = kept s := rfl
@[simp] theorem kept_flags (s : State) (flags : PState) : kept (s.setPState flags) = kept s := rfl
@[simp] theorem kept_mem (s : State) (mem : Arm64.Memory) : kept (s.setMem mem) = kept s := rfl

private theorem kept_reg (s : State) (i : BitVec 5) (value : Addr)
    (scratch : i = 0#5 ∨ i = 1#5) :
    kept (s.writeReg64 (.gpr i) value) = kept s := by
  have notZR : (i == 31#5) = false := by rcases scratch with rfl | rfl <;> rfl
  simp only [kept, State.writeReg64, notZR, Bool.false_eq_true, if_false]
  congr
  funext j
  by_cases masked : j = 0#5 ∨ j = 1#5
  · simp [masked]
  · have different : j ≠ i := fun eq => masked (eq.symm ▸ scratch)
    simp [masked, RegFile.read, RegFile.write, different]

@[simp] private theorem kept_x0 (s : State) (value : Addr) :
    kept (s.writeReg64 .x0 value) = kept s := kept_reg s 0 value (.inl rfl)

@[simp] private theorem kept_x1 (s : State) (value : Addr) :
    kept (s.writeReg64 .x1 value) = kept s := kept_reg s 1 value (.inr rfl)

theorem kept_link {s t : State} (same : kept t = kept s) : t.readReg64 .lr = s.readReg64 .lr :=
  congrArg (fun u => u.readReg64 .lr) same

theorem kept_status {s t : State} (same : kept t = kept s) : t.status = s.status :=
  congrArg (fun u => u.status) same

set_option maxHeartbeats 2500000 in
theorem wordRound {base continuation : Addr} {s : State} {n : Nat}
    (entry : Cursor base continuation s (8 + n)) (pc : s.pc = base) :
    let endState := (consumed 8 (wordStored ((compared s).setPC (base + 8)))).setPC base
    Replay base continuation s (wordSites base (s.readReg64 .x0)) endState ∧
    Cursor base continuation endState n ∧
    endState.mem = fill s.mem (s.readReg64 .x0) 8 ∧ endState.readReg64 .x0 = s.readReg64 .x0 + 8 := by
  let t := compared s
  let u := t.setPC (base + 8)
  let v := wordStored u
  let w := consumed 8 v
  let q := w.setPC base
  have lt : ¬ s.readReg64 .x1 < 8 := by
    change ¬ (s.readReg64 .x1).toNat < 8
    have := entry.count
    omega
  have tPC : t.pc = base + 4 := by change s.pc + 4 = _; rw [pc]
  have vPC : v.pc = base + 12 := by
    change base + 8 + 4 = _
    rw [BitVec.add_assoc]
    rfl
  have wPC : w.pc = base + 16 := by
    change v.pc + 4 = _
    rw [vPC, BitVec.add_assoc]
    rfl
  obtain ⟨one, rest⟩ := fill_writable entry.writable
  have apart : Away base (s.readReg64 .x0) 8 :=
    fun a code inside => entry.disjoint a code (inside.prefix (by omega))
  have vLive : Live base continuation v :=
    ⟨fill_image entry.live.image apart, entry.live.running, entry.live.returnSeparate⟩
  have c0 := retire_at (i := 0) entry.live (by simpa using pc) (next := t) (compare_effect base s)
  have c1 := retire_at (i := 1) (live_same entry.live (s := s) (next := t) rfl rfl) tPC
    (next := u) (by
      change (program base).evalInst branchToBytes (compared s) = _
      rw [branchWord_effect, if_neg lt, pc])
  have c2 := retire_at (i := 2) (live_same entry.live (s := s) (next := u) rfl rfl) rfl
    (next := v) (writeWord_effect base u one)
  have c3 := retire_at (i := 3) vLive vPC (next := w) (subEight_effect base v)
  have c4 := retire_at (i := 4) (live_same vLive (s := v) (next := w) rfl rfl) wPC
    (next := q) (by
      change (program base).evalInst wordBack w = q
      rw [wordBack_effect, wPC, BitVec.add_sub_cancel])
  change Replay base continuation s [observe s instructions[0]!] t at c0
  change Replay base continuation t [observe t instructions[1]!] u at c1
  change Replay base continuation u [observe u instructions[2]!] v at c2
  change Replay base continuation v [observe v instructions[3]!] w at c3
  change Replay base continuation w [observe w instructions[4]!] q at c4
  have trace : Replay base continuation s (wordSites base (s.readReg64 .x0)) q := by
    change Replay base continuation s
      [⟨base, compare, none⟩, ⟨base + 4, branchToBytes, none⟩, ⟨base + 8, storeWord, some (s.readReg64 .x0, 8)⟩,
       ⟨base + 12, subEight, none⟩, ⟨base + 16, wordBack, none⟩] q
    have h0 : observe s instructions[0]! = ⟨base, compare, none⟩ := by change Observation.mk s.pc compare none = _; rw [pc]
    have h1 : observe t instructions[1]! = ⟨base + 4, branchToBytes, none⟩ := by change Observation.mk t.pc branchToBytes none = _; rw [tPC]
    have h2 : observe u instructions[2]! = ⟨base + 8, storeWord, some (s.readReg64 .x0, 8)⟩ := rfl
    have h3 : observe v instructions[3]! = ⟨base + 12, subEight, none⟩ := by change Observation.mk v.pc subEight none = _; rw [vPC]
    have h4 : observe w instructions[4]! = ⟨base + 16, wordBack, none⟩ := by change Observation.mk w.pc wordBack none = _; rw [wPC]
    simpa only [h0, h1, h2, h3, h4, List.singleton_append] using
      replay_append c0 (replay_append c1 (replay_append c2 (replay_append c3 c4)))
  have pointer : q.readReg64 .x0 = s.readReg64 .x0 + 8 := rfl
  change Replay base continuation s (wordSites base (s.readReg64 .x0)) q ∧ Cursor base continuation q n ∧
    q.mem = fill s.mem (s.readReg64 .x0) 8 ∧ q.readReg64 .x0 = s.readReg64 .x0 + 8
  refine ⟨trace, ⟨⟨vLive.image, vLive.running, vLive.returnSeparate⟩, ?_, ?_, ?_⟩, rfl, pointer⟩
  · change ((s.readReg64 .x1) - 8).toNat = n
    rw [BitVec.toNat_sub_of_le (BitVec.not_lt.mp lt)]
    change (s.readReg64 .x1).toNat - 8 = n
    have := entry.count
    omega
  · rw [pointer]
    exact rest
  · rw [pointer]
    change Away base (s.readReg64 .x0 + BitVec.ofNat 64 8) n
    intro a code inside
    apply entry.disjoint a code
    exact Within.suffix (m := 8) inside

theorem wordFinish {base continuation : Addr} {s : State} {n : Nat}
    (entry : Cursor base continuation s n) (pc : s.pc = base) (small : n < 8) :
    let next := (compared s).setPC (base + 20)
    Replay base continuation s (wordTrace base (s.readReg64 .x0) 0) next ∧
    Cursor base continuation next n ∧ next.mem = s.mem ∧ next.readReg64 .x0 = s.readReg64 .x0 := by
  let t := compared s
  let u := t.setPC (base + 20)
  have lt : s.readReg64 .x1 < 8 := by
    change (s.readReg64 .x1).toNat < 8
    rwa [entry.count]
  have tPC : t.pc = base + 4 := by change s.pc + 4 = _; rw [pc]
  have c0 := retire_at (i := 0) entry.live (by simpa using pc) (next := t) (compare_effect base s)
  have c1 := retire_at (i := 1) (live_same entry.live (s := s) (next := t) rfl rfl) tPC
    (next := u) (by
      change (program base).evalInst branchToBytes (compared s) = _
      rw [branchWord_effect, if_pos lt, pc])
  have h0 : observe s instructions[0]! = ⟨base, compare, none⟩ := by change Observation.mk s.pc compare none = _; rw [pc]
  have h1 : observe t instructions[1]! = ⟨base + 4, branchToBytes, none⟩ := by change Observation.mk t.pc branchToBytes none = _; rw [tPC]
  change Replay base continuation s [observe s instructions[0]!] t at c0
  change Replay base continuation t [observe t instructions[1]!] u at c1
  exact ⟨by simpa only [wordTrace, h0, h1, List.singleton_append] using replay_append c0 c1,
    ⟨live_same entry.live rfl rfl, entry.count, entry.writable, entry.disjoint⟩, rfl, rfl⟩

set_option maxHeartbeats 800000 in
theorem byteRound {base continuation : Addr} {s : State} {n : Nat}
    (entry : Cursor base continuation s (1 + n)) (pc : s.pc = base + 20) :
    let next := (consumed 1 (byteStored s.advancePC)).setPC (base + 20)
    Replay base continuation s (byteSites base (s.readReg64 .x0)) next ∧
    Cursor base continuation next n ∧
    next.mem = fill s.mem (s.readReg64 .x0) 1 ∧ next.readReg64 .x0 = s.readReg64 .x0 + 1 := by
  let t := s.advancePC
  let u := byteStored t
  let v := consumed 1 u
  let w := v.setPC (base + 20)
  have nonzero : s.readReg64 .x1 ≠ 0 := by
    intro zero
    have count := entry.count
    rw [zero] at count
    change 0 = 1 + n at count
    omega
  have tPC : t.pc = base + 24 := by change s.pc + 4 = _; rw [pc, BitVec.add_assoc]; rfl
  have uPC : u.pc = base + 28 := by change t.pc + 4 = _; rw [tPC, BitVec.add_assoc]; rfl
  have vPC : v.pc = base + 32 := by change u.pc + 4 = _; rw [uPC, BitVec.add_assoc]; rfl
  obtain ⟨one, rest⟩ := fill_writable entry.writable
  have apart : Away base (s.readReg64 .x0) 1 :=
    fun a code inside => entry.disjoint a code (inside.prefix (by omega))
  have uLive : Live base continuation u :=
    ⟨fill_image entry.live.image apart, entry.live.running, entry.live.returnSeparate⟩
  have c0 := retire_at (i := 5) entry.live pc (next := t) (by
    change (program base).evalInst branchToRet s = _
    rw [branchByte_effect, if_neg nonzero])
  have c1 := retire_at (i := 6) (live_same entry.live (s := s) (next := t) rfl rfl) tPC
    (next := u) (writeByte_effect base t one)
  have c2 := retire_at (i := 7) uLive uPC (next := v) (subOne_effect base u)
  have c3 := retire_at (i := 8) (live_same uLive (s := u) (next := v) rfl rfl) vPC
    (next := w) (by
      change (program base).evalInst byteBack v = w
      rw [byteBack_effect, vPC, BitVec.sub_eq_add_neg, BitVec.add_assoc]
      rfl)
  change Replay base continuation s [observe s instructions[5]!] t at c0
  change Replay base continuation t [observe t instructions[6]!] u at c1
  change Replay base continuation u [observe u instructions[7]!] v at c2
  change Replay base continuation v [observe v instructions[8]!] w at c3
  have trace : Replay base continuation s (byteSites base (s.readReg64 .x0)) w := by
    have h0 : observe s instructions[5]! = ⟨base + 20, branchToRet, none⟩ := by
      change Observation.mk s.pc branchToRet none = _
      rw [pc]
    have h1 : observe t instructions[6]! = ⟨base + 24, storeByte, some (s.readReg64 .x0, 1)⟩ := by
      change Observation.mk t.pc storeByte (some (s.readReg64 .x0, 1)) = _
      rw [tPC]
    have h2 : observe u instructions[7]! = ⟨base + 28, subOne, none⟩ := by
      change Observation.mk u.pc subOne none = _
      rw [uPC]
    have h3 : observe v instructions[8]! = ⟨base + 32, byteBack, none⟩ := by
      change Observation.mk v.pc byteBack none = _
      rw [vPC]
    simpa only [byteSites, h0, h1, h2, h3, List.singleton_append] using
      replay_append c0 (replay_append c1 (replay_append c2 c3))
  have pointer : w.readReg64 .x0 = s.readReg64 .x0 + 1 := rfl
  change Replay base continuation s (byteSites base (s.readReg64 .x0)) w ∧ Cursor base continuation w n ∧
    w.mem = fill s.mem (s.readReg64 .x0) 1 ∧ w.readReg64 .x0 = s.readReg64 .x0 + 1
  refine ⟨trace, ⟨⟨uLive.image, uLive.running, uLive.returnSeparate⟩, ?_, ?_, ?_⟩, rfl, pointer⟩
  · change ((s.readReg64 .x1) - 1).toNat = n
    have oneLE : (1 : Addr) ≤ s.readReg64 .x1 := by
      change 1 ≤ (s.readReg64 .x1).toNat
      have := entry.count
      omega
    rw [BitVec.toNat_sub_of_le oneLE]
    change (s.readReg64 .x1).toNat - 1 = n
    have := entry.count
    omega
  · rw [pointer]
    exact rest
  · rw [pointer]
    exact fun a code inside => entry.disjoint a code (Within.suffix (m := 1) inside)

theorem byteFinish {base continuation : Addr} {s : State}
    (entry : Cursor base continuation s 0) (pc : s.pc = base + 20) :
    let next := (s.setPC (base + 36)).setPC (s.readReg64 .lr)
    Replay base continuation s (byteTrace base (s.readReg64 .x0) 0) next ∧
    next.mem = s.mem ∧ next.readReg64 .x0 = s.readReg64 .x0 := by
  let t := s.setPC (base + 36)
  let u := t.setPC (s.readReg64 .lr)
  have zero : s.readReg64 .x1 = 0 := BitVec.eq_of_toNat_eq entry.count
  have c0 := retire_at (i := 5) entry.live pc (next := t) (by
    change (program base).evalInst branchToRet s = t
    rw [branchByte_effect, if_pos zero, pc, BitVec.add_assoc]
    rfl)
  have c1 := retire_at (i := 9) (live_same entry.live (s := s) (next := t) rfl rfl) rfl
    (next := u) (ret_effect base t)
  have h0 : observe s instructions[5]! = ⟨base + 20, branchToRet, none⟩ := by
    change Observation.mk s.pc branchToRet none = _
    rw [pc]
  have h1 : observe t instructions[9]! = ⟨base + 36, ret, none⟩ := rfl
  change Replay base continuation s [observe s instructions[5]!] t at c0
  change Replay base continuation t [observe t instructions[9]!] u at c1
  exact ⟨by simpa only [byteTrace, h0, h1, List.singleton_append] using replay_append c0 c1, rfl, rfl⟩

theorem wordLoop {base continuation : Addr} {s : State} (q r : Nat)
    (entry : Cursor base continuation s (8 * q + r)) (pc : s.pc = base) (small : r < 8) :
    ∃ t, Replay base continuation s (wordTrace base (s.readReg64 .x0) q) t ∧
      Cursor base continuation t r ∧ t.pc = base + 20 ∧ kept t = kept s ∧
      t.mem = fill s.mem (s.readReg64 .x0) (8 * q) ∧
      t.readReg64 .x0 = s.readReg64 .x0 + BitVec.ofNat 64 (8 * q) := by
  induction q generalizing s with
  | zero =>
    have entry' : Cursor base continuation s r := by simpa using entry
    obtain ⟨trace, exited, mem, ptr⟩ := wordFinish entry' pc small
    refine ⟨_, trace, exited, rfl, ?_, ?_, ?_⟩
    · simp [compared]
    · simpa [fill, Memory.writeBytes] using mem
    · simpa using ptr
  | succ q ih =>
    have entry' : Cursor base continuation s (8 + (8 * q + r)) := by
      rwa [show 8 + (8 * q + r) = 8 * (q + 1) + r by omega]
    obtain ⟨round, cursor, written, advanced⟩ := wordRound entry' pc
    obtain ⟨t, atTail, finished, exitPC, frame, finalMem, finalPtr⟩ := ih cursor rfl
    refine ⟨t, ?_, finished, exitPC, ?_, ?_, ?_⟩
    · rw [wordTrace, ← advanced]
      exact replay_append round atTail
    · rw [frame]
      simp [consumed, wordStored, compared]
    · rw [finalMem, written, advanced, show 8 * (q + 1) = 8 + 8 * q by omega, fill_split]
      rfl
    · rw [finalPtr, advanced, show 8 * (q + 1) = 8 + 8 * q by omega, BitVec.ofNat_add, BitVec.add_assoc]
      rfl

theorem byteLoop {base continuation : Addr} {s : State} (n : Nat)
    (entry : Cursor base continuation s n) (pc : s.pc = base + 20) :
    ∃ t, Replay base continuation s (byteTrace base (s.readReg64 .x0) n) t ∧
      t.pc = s.readReg64 .lr ∧ kept t = kept s ∧
      t.mem = fill s.mem (s.readReg64 .x0) n ∧
      t.readReg64 .x0 = s.readReg64 .x0 + BitVec.ofNat 64 n ∧ t.readReg64 .x1 = 0 := by
  induction n generalizing s with
  | zero =>
    obtain ⟨trace, mem, ptr⟩ := byteFinish entry pc
    refine ⟨_, trace, rfl, by simp, mem, ?_, ?_⟩
    · simpa using ptr
    · exact BitVec.eq_of_toNat_eq entry.count
  | succ n ih =>
    have entry' : Cursor base continuation s (1 + n) := by rwa [Nat.add_comm]
    obtain ⟨round, cursor, written, advanced⟩ := byteRound entry' pc
    obtain ⟨t, atTail, retPC, frame, finalMem, finalPtr, counter⟩ := ih cursor rfl
    have keptRound : kept ((consumed 1 (byteStored s.advancePC)).setPC (base + 20)) = kept s := by
      simp [consumed, byteStored]
    refine ⟨t, ?_, retPC.trans (kept_link keptRound), frame.trans keptRound, ?_, ?_, counter⟩
    · rw [byteTrace, ← advanced]
      exact replay_append round atTail
    · rw [finalMem, written, advanced, ← Nat.add_comm 1 n, fill_split]
      rfl
    · rw [finalPtr, advanced, ← Nat.add_comm 1 n, BitVec.ofNat_add, BitVec.add_assoc]
      rfl

theorem wholeCall {base continuation : Addr} {s : State} {n : Nat}
    (entry : Cursor base continuation s n) (pc : s.pc = base) :
    ∃ t, Replay base continuation s (callTrace base (s.readReg64 .x0) n) t ∧
      t.pc = s.readReg64 .lr ∧ kept t = kept s ∧
      t.mem = fill s.mem (s.readReg64 .x0) n ∧
      t.readReg64 .x0 = s.readReg64 .x0 + BitVec.ofNat 64 n ∧ t.readReg64 .x1 = 0 := by
  have split : 8 * (n / 8) + n % 8 = n := by omega
  have entry' : Cursor base continuation s (8 * (n / 8) + n % 8) := by rwa [split]
  obtain ⟨u, words, cursor, upc, uframe, umem, uptr⟩ := wordLoop (n / 8) (n % 8) entry' pc (by omega)
  obtain ⟨t, bytes, retPC, frame, finalMem, finalPtr, counter⟩ := byteLoop (n % 8) cursor upc
  refine ⟨t, ?_, retPC.trans (kept_link uframe), frame.trans uframe, ?_, ?_, counter⟩
  · rw [callTrace, ← uptr]
    exact replay_append words bytes
  · rw [finalMem, umem, uptr, ← fill_split, split]
  · rw [finalPtr, uptr, BitVec.add_assoc, ← BitVec.ofNat_add, split]

end Discv5.Zero.ARM64
