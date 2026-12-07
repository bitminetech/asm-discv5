import Proofs.Discv5EntrySetARM64Tail

namespace Discv5.EntrySet.ARM64

open Arm64 Discv5.Baseline
open Discv5.Model.MsgField.ARM64 (writeAt)
open Discv5.Bucket.ARM64 (Access offset_in saved_length slot wordBytes write64_bytes)
open Discv5.Copy.ARM64 (Within writeBytes_outside)

set_option maxRecDepth 10000
set_option maxHeartbeats 2500000

def StackSnapshot (s : State) (m : Memory) : Prop :=
  ∀ a, (stack s).Contains a → m.cells a = (spilled s).cells a

theorem stack_write_away {s : State} (entry : Entry s) {m : Memory} (kept : StackSnapshot s m)
    (base : Address) (bytes : List (BitVec 8)) (fits : ∀ a, Within base bytes.length a → (table s).Contains a) :
    StackSnapshot s (m.writeBytes base bytes) := by
  intro a owns
  rw [writeBytes_outside _ _ _ _ (fun hit => entry.stackApart (table s) (by simp) a owns (fits a hit))]
  exact kept a owns

theorem shifted_stack {s : State} (entry : Entry s) {m : Memory} (kept : StackSnapshot s m)
    (n k : Nat) (fit : n < capacity) : StackSnapshot s (shiftTail s n k m) := by
  induction k generalizing n m with
  | zero => exact kept
  | succ k ih =>
    apply ih (n := n - 1) _ (by omega)
    apply stack_write_away entry kept
    intro a owns
    rw [slot_bytes_length] at owns
    exact slot_subset entry fit (by simp) owns

theorem count_stack {s : State} (entry : Entry s) {m : Memory} (kept : StackSnapshot s m) :
    StackSnapshot s (countUpdated s m) := by
  unfold countUpdated
  rw [write64_bytes]
  apply stack_write_away entry kept
  intro a owns
  rcases owns with ⟨i, hi, rfl⟩
  have valid := entry.readValid (table s) (by simp [readRegions])
  apply offset_in valid
  change i < 8 at hi
  change i < 8 + capacity * slotSize
  omega

theorem install_stack {s : State} (entry : Entry s) {m : Memory} (kept : StackSnapshot s m)
    {i : Nat} (fit : i < capacity) : StackSnapshot s (installMemory s i m) := by
  have keyBound : 8 + keyLength s ≤ slotSize := by
    have q := entry.keySize.2
    change keyLength s ≤ 16 at q
    change 8 + keyLength s ≤ 96
    omega
  have valueBound : 24 + valueLength s ≤ slotSize := by
    have q := entry.valueSize
    change valueLength s ≤ 64 at q
    change 24 + valueLength s ≤ 96
    omega
  unfold installMemory
  apply stack_write_away entry
  · apply stack_write_away entry
    · change StackSnapshot s ((m.writeBytes (slotAddress s i) [((s.readReg64 .x2).truncate 8)]).writeBytes
        (slotAddress s i + 1) [((s.readReg64 .x4).truncate 8)])
      apply stack_write_away entry
      · apply stack_write_away entry kept
        intro a owns
        exact slot_subset entry fit (off:=0) (width:=1) (by decide) (by simpa [slot_region_base] using owns)
      · intro a owns
        exact slot_subset entry fit (off:=1) (width:=1) (by decide) (by simpa [slot_region_base] using owns)
    · intro a owns
      rw [Discv5.Copy.ARM64.readBytes_length] at owns
      exact slot_subset entry fit keyBound (by simpa [slot_region_base] using owns)
  · intro a owns
    rw [Discv5.Copy.ARM64.readBytes_length] at owns
    exact slot_subset entry fit valueBound (by simpa [slot_region_base] using owns)

theorem stack_after {s : State} (entry : Entry s) (o : Outcome)
    (fits : ∀ i, o = .replaced i ∨ o = .inserted i → i < capacity)
    (room : ∀ i, o = .inserted i → count s < capacity) :
    StackSnapshot s (outputMemory s o) := by
  cases o with
  | full => exact fun _ _ => rfl
  | replaced i => exact install_stack entry (fun _ _ => rfl) (fits i (.inl rfl))
  | inserted i =>
    exact install_stack entry (count_stack entry (shifted_stack entry (fun _ _ => rfl)
      (count s) (count s-i) (room i rfl))) (fits i (.inr rfl))

theorem read64_congr {old new : Memory} {a : Address}
    (same : ∀ i < 8, new.cells (a + BitVec.ofNat 64 i) = old.cells (a + BitVec.ofNat 64 i)) :
    new.read64 a = old.read64 a := by
  have byte (i : Nat) (fits : i < 8) : new.read8 (a + BitVec.ofNat 64 i) = old.read8 (a + BitVec.ofNat 64 i) := by
    unfold Memory.read8
    rw [same i fits]
  unfold Memory.read64
  rw [byte 0 (by decide), byte 1 (by decide), byte 2 (by decide), byte 3 (by decide), byte 4 (by decide),
    byte 5 (by decide), byte 6 (by decide), byte 7 (by decide)]

theorem saved_after {s : State} (entry : Entry s) {m : Memory} (frame : DataFrame s m)
    (saved : StackSnapshot s m) : SavedFrame s m := by
  refine ⟨frame.caller_image entry, ?_, ?_⟩
  · intro k hi
    apply read64_congr
    intro j hj
    apply saved
    unfold slot
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]
    exact offset_in (stack_valid entry) (by change 8*k+j < 96; omega)
  · intro k hi
    exact read_piece m (stack s) (off:=8*k) (width:=8) (by change 8*k+8 ≤ 96; omega)
      (frame.reads _ (by simp [readRegions]))

def finalRetirement (s : State) (o : Outcome) : List Event :=
  (if o = .full then [marked s 73] else [marked s 71, marked s 72]) ++ (finishTrace s).map Event.caller

theorem status_prefix {s u : State} (entry : Entry s) (frame : DataFrame s u.mem)
    (status : u.status = .Running) (o : Outcome)
    (pc : u.pc = sitePC s.pc (if o = .full then 73 else 71))
    (sp : u.sp = (stack s).base) (saved : StackSnapshot s u.mem) :
    ∃ t events, Replay s.pc (continuation s) u events t ∧ t.pc = continuation s ∧ t.sp = s.sp ∧
      t.status = .Running ∧ Nonvolatile s t ∧ t.mem = u.mem ∧ t.readReg64 .x0 = returnCode o ∧ events = finalRetirement s o := by
  have frameReady := saved_after entry frame saved
  cases o with
  | full =>
    let v := writeAt u 0 1 (sitePC s.pc 74)
    have first := constant_at (s:=u) (i:=73) (next:=74) entry frameReady.loaded status pc
      0 1 (by decide) rfl (site_add _ _ _ _ (by decide))
    have ready : AfterCursor s 74 v := ⟨rfl, status, frameReady, sp⟩
    obtain ⟨t, back, actual, rsp, live, mem, abi, _, _, code⟩ := finish entry ready
    exact ⟨t, _, first.append back, actual, rsp, live, abi, mem, code, rfl⟩
  | replaced i | inserted i =>
    let v := writeAt u 0 0 (sitePC s.pc 72)
    have first := constant_at (s:=u) (i:=71) (next:=72) entry frameReady.loaded status pc
      0 0 (by decide) rfl (site_add _ _ _ _ (by decide))
    have edge := jump_at (s:=v) (i:=72) (next:=74) entry frameReady.loaded status rfl
      8 rfl (site_add _ _ _ _ (by decide))
    have ready : AfterCursor s 74 (v.setPC (sitePC s.pc 74)) := ⟨rfl, status, frameReady, sp⟩
    obtain ⟨t, back, actual, rsp, live, mem, abi, _, _, code⟩ := finish entry ready
    exact ⟨t, _, first.append (edge.append back), actual, rsp, live, abi, mem, code, rfl⟩

end Discv5.EntrySet.ARM64
