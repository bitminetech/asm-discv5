import Proofs.Discv5LookupDistancesARM64Call

namespace Discv5.LookupDistances.ARM64

open Arm64 Discv5.Baseline
open Discv5.Bucket.ARM64 (offset_in savedBytes saved_length saveOrder slot slot_second
  saved_pair load_offset load_last loadPair sp_aligned write_bytes_preserves_read read_from_byte_grants)

structure BeforeRestore (initial current : State) : Prop where
  pc : current.pc = initial.pc + 132
  sp : current.sp = (stack initial).base
  running : current.status = .Running
  memory : current.mem = initial.mem.writeBytes (stack initial).base (savedBytes initial 6)

def restoring (initial current : State) : Nat → State
  | 0 => current
  | n + 1 =>
    let (r, q) := saveOrder (5 - n)
    let set := ((restoring initial current n).writeReg64 r (initial.readReg64 r)).writeReg64 q (initial.readReg64 q)
    set.setPC (initial.pc + BitVec.ofNat 64 (132 + 4 * (n + 1)))

def restoreEvent (s : State) (n : Nat) : Access :=
  ⟨s.pc + BitVec.ofNat 64 (132 + 4 * n), some (slot (stack s).base (2 * (5 - n)), 16), none⟩

def restoreTrace (s : State) : List Access :=
  [restoreEvent s 0, restoreEvent s 1, restoreEvent s 2, restoreEvent s 3, restoreEvent s 4]

private theorem restore_site (n : Nat) (within : n < 5) :
    instructions[33 + n]! = .ldp .W64 false (saveOrder (5 - n)).1 (saveOrder (5 - n)).2
      (.Offset .sp (BitVec.ofNat 64 (16 * (5 - n)))) := by
  have cases : n = 0 ∨ n = 1 ∨ n = 2 ∨ n = 3 ∨ n = 4 := by omega
  rcases cases with rfl | rfl | rfl | rfl | rfl <;> rfl

theorem restore_frame {s t : State} (atExit : BeforeRestore s t) {n : Nat} (within : n ≤ 5) :
    (restoring s t n).mem = s.mem.writeBytes (stack s).base (savedBytes s 6) ∧
    (restoring s t n).sp = (stack s).base ∧ (restoring s t n).status = .Running ∧
    (restoring s t n).pc = s.pc + BitVec.ofNat 64 (132 + 4 * n) := by
  have cases : n = 0 ∨ n = 1 ∨ n = 2 ∨ n = 3 ∨ n = 4 ∨ n = 5 := by omega
  rcases cases with rfl | rfl | rfl | rfl | rfl | rfl
  · exact ⟨atExit.memory, atExit.sp, atExit.running, atExit.pc⟩
  all_goals exact ⟨atExit.memory, atExit.sp, atExit.running, rfl⟩

theorem spill_readable {s : State} (entry : Entry s) (length index : Nat) (inside : index < 12) :
    (s.mem.writeBytes (stack s).base (savedBytes s length)).canRead (slot (stack s).base index) 8 = true := by
  apply write_bytes_preserves_read
  apply read_from_byte_grants
  intro i hi
  rw [slot, BitVec.add_assoc, ← BitVec.ofNat_add]
  exact entry.stackRead (8 * index + i) (by omega)

set_option maxHeartbeats 3000000 in
private theorem restore_pair {s t : State} (entry : Entry s) (atExit : BeforeRestore s t)
    (n : Nat) (within : n < 5) :
    Replay s.pc (continuation s) (restoring s t n) [restoreEvent s n] (restoring s t (n + 1)) := by
  let u := restoring s t n
  let k := 5 - n
  let i : Fin 40 := ⟨33 + n, by omega⟩
  obtain ⟨mem, sp, running, pc⟩ := restore_frame atExit (n := n) (by omega)
  have loaded : ImageLoaded s.pc u.mem := by
    change ImageLoaded s.pc (restoring s t n).mem
    rw [mem]
    exact caller_image_spill (s := s) entry (bytes := savedBytes s 6) (by rw [saved_length]; decide)
  have aligned : u.spAligned = true := sp_aligned (by change (restoring s t n).sp.toNat % 16 = 0; rw [sp]; exact stack_aligned entry)
  have address : u.sp + BitVec.ofNat 64 (16 * k) = slot (stack s).base (2 * k) := by
    change (restoring s t n).sp + _ = _
    rw [sp, slot, show 16 * k = 8 * (2 * k) by omega]
  have left : u.mem.canRead (u.sp + BitVec.ofNat 64 (16 * k)) 8 = true := by
    rw [address]
    change (restoring s t n).mem.canRead _ _ = _
    rw [mem]
    exact spill_readable entry 6 (2 * k) (by dsimp [k]; omega)
  have right : u.mem.canRead (u.sp + BitVec.ofNat 64 (16 * k) + 8#64) 8 = true := by
    rw [address, slot_second]
    change (restoring s t n).mem.canRead _ _ = _
    rw [mem]
    exact spill_readable entry 6 (2 * k + 1) (by dsimp [k]; omega)
  have site : u.pc = s.pc + BitVec.ofNat 64 (4 * i.val) := by
    change (restoring s t n).pc = s.pc + BitVec.ofNat 64 (4 * (33 + n))
    rw [pc, show 132 + 4 * n = 4 * (33 + n) by omega]
  have stepped : (program s.pc).evalInst instructions[i.val]! u = restoring s t (n + 1) := by
    change (Discv5.Bucket.ARM64.program s.pc).evalInst instructions[33 + n]! u = _
    rw [restore_site n within, load_offset _ _ _ _ _ aligned left right]
    unfold loadPair
    change ((u.writeReg64 (saveOrder k).1 (u.mem.read64 (u.sp + BitVec.ofNat 64 (16 * k)))).writeReg64
      (saveOrder k).2 (u.mem.read64 (u.sp + BitVec.ofNat 64 (16 * k) + 8#64))).advancePC = _
    rw [address, slot_second]
    have view : u.mem = s.mem.writeBytes (stack s).base (savedBytes s 6) := mem
    rw [view]
    obtain ⟨a, b⟩ := saved_pair s 6 (by decide) (k := k) (by dsimp [k]; omega)
    rw [a, b]
    have nextPc : u.pc + 4#64 = s.pc + BitVec.ofNat 64 (132 + 4 * (n + 1)) := by
      change (restoring s t n).pc + 4#64 = _
      rw [pc, BitVec.add_assoc]
      change s.pc + (BitVec.ofNat 64 (132 + 4 * n) + BitVec.ofNat 64 4) = _
      rw [← BitVec.ofNat_add, show 132 + 4 * n + 4 = 132 + 4 * (n + 1) by omega]
    simp only [restoring, State.advancePC, State.writeReg64, State.setPC] at nextPc ⊢
    simp only [u, k] at nextPc ⊢
    rw [nextPc]
  have run := retire_at (s := u) entry i loaded running site stepped
  change Replay s.pc (continuation s) u [observe u instructions[33 + n]!] _ at run
  rw [restore_site n within] at run
  have observed : observe u (.ldp .W64 false (saveOrder k).1 (saveOrder k).2
       (.Offset .sp (BitVec.ofNat 64 (16 * k)))) = restoreEvent s n := by
    change (⟨u.pc, some (u.sp + BitVec.ofNat 64 (16 * k), 16), none⟩ : Access) = _
    rw [address]
    change (⟨(restoring s t n).pc, _, none⟩ : Access) = _
    rw [pc]
    rfl
  rwa [observed] at run

theorem restore_five {s t : State} (entry : Entry s) (atExit : BeforeRestore s t) :
    Replay s.pc (continuation s) t (restoreTrace s) (restoring s t 5) :=
  (restore_pair entry atExit 0 (by decide)).append ((restore_pair entry atExit 1 (by decide)).append
    ((restore_pair entry atExit 2 (by decide)).append ((restore_pair entry atExit 3 (by decide)).append
      (restore_pair entry atExit 4 (by decide)))))

def restored (s t : State) : State :=
  let frame := ((restoring s t 5).writeReg64 .sp s.sp).writeReg64 (.gpr 29) (s.readReg64 (.gpr 29))
  (frame.writeReg64 .lr (continuation s)).setPC (s.pc + 156)

def returned (s t : State) : State := (restored s t).setPC (continuation s)

def returnTrace (s : State) : List Access :=
  [⟨s.pc + 152, some ((stack s).base, 16), none⟩, ⟨s.pc + 156, none, none⟩]

set_option maxRecDepth 5000 in
set_option maxHeartbeats 3000000 in
theorem restore_return {s t : State} (entry : Entry s) (atExit : BeforeRestore s t) :
    Replay s.pc (continuation s) (restoring s t 5) (returnTrace s) (returned s t) := by
  let u := restoring s t 5
  obtain ⟨mem, sp, running, pc⟩ := restore_frame atExit (n := 5) (by decide)
  have aligned : u.spAligned = true := sp_aligned (by change (restoring s t 5).sp.toNat % 16 = 0; rw [sp]; exact stack_aligned entry)
  have image := caller_image_spill (s := s) entry (bytes := savedBytes s 6) (by rw [saved_length]; decide)
  have loaded : ImageLoaded s.pc u.mem := mem.symm ▸ image
  have slot0 : slot (stack s).base 0 = (stack s).base := BitVec.add_zero _
  have slot1 : slot (stack s).base 1 = (stack s).base + 8#64 := rfl
  have left : u.mem.canRead u.sp 8 = true := by
    have grant := spill_readable entry 6 0 (by decide)
    rw [slot0] at grant
    change (restoring s t 5).mem.canRead (restoring s t 5).sp 8 = true
    rwa [mem, sp]
  have right : u.mem.canRead (u.sp + 8) 8 = true := by
    have grant := spill_readable entry 6 1 (by decide)
    rw [slot1] at grant
    change (restoring s t 5).mem.canRead ((restoring s t 5).sp + 8) 8 = true
    rwa [mem, sp]
  have retireRestore : (program s.pc).evalInst instructions[38]! u = restored s t := by
    change (Discv5.Bucket.ARM64.program s.pc).evalInst (.ldp .W64 false (.gpr 29) .lr (.PostIndex .sp 96)) u = _
    rw [load_last _ _ aligned left right]
    unfold loadPair
    obtain ⟨fp, lr⟩ := saved_pair s 6 (by decide) (k := 0) (by decide)
    change (s.mem.writeBytes (stack s).base (savedBytes s 6)).read64 (slot (stack s).base 0) =
      s.readReg64 (.gpr 29) at fp
    change (s.mem.writeBytes (stack s).base (savedBytes s 6)).read64 (slot (stack s).base 1) =
      s.readReg64 .lr at lr
    rw [slot0] at fp
    rw [slot1] at lr
    change ((((u.writeReg64 .sp (u.sp + 96#64)).writeReg64 (.gpr 29) (u.mem.read64 u.sp)).writeReg64
      .lr (u.mem.read64 (u.sp + 8#64))).advancePC) = _
    have uMem : u.mem = _ := mem
    have uSp : u.sp = _ := sp
    rw [uMem, uSp, fp, lr]
    have popped : (stack s).base + 96#64 = s.sp := by
      change s.sp - 96#64 + 96#64 = s.sp
      rw [BitVec.sub_eq_add_neg, BitVec.add_assoc, show -96#64 + 96#64 = 0#64 by decide, BitVec.add_zero]
    rw [popped]
    have nextPc : u.pc + 4#64 = s.pc + 156 := by
      change (restoring s t 5).pc + 4#64 = _
      rw [pc, BitVec.add_assoc]
      rfl
    simp only [restored, State.advancePC, State.setPC, State.writeReg64]
    rw [nextPc]
    rfl
  have restoredImage : ImageLoaded s.pc (restored s t).mem := mem.symm ▸ image
  have retireReturn : (program s.pc).evalInst instructions[39]! (restored s t) = returned s t := by
    change (restored s t).setPC ((restored s t).readReg64 .lr) = _
    rfl
  have load := retire_at (s := u) entry 38 loaded running pc retireRestore
  have jump := retire_at (s := restored s t) entry 39 restoredImage running rfl retireReturn
  change Replay s.pc (continuation s) u [⟨u.pc, some (u.sp, 16), none⟩] (restored s t) at load
  have location : u.pc = s.pc + 152 := pc
  have pointer : u.sp = (stack s).base := sp
  rw [location, pointer] at load
  exact load.append jump

end Discv5.LookupDistances.ARM64
