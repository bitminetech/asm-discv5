import Proofs.Discv5BucketARM64Saved

namespace Discv5.Bucket.ARM64

open Arm64 Discv5.Baseline

structure AfterCall (initial current : State) : Prop where
  returned : current.pc = resume initial.pc
  running : current.status = .Running
  stackPointer : current.sp = (stack initial).base
  memory : current.mem = initial.mem.writeBytes (stack initial).base (savedBytes initial 6)
  saved : ∀ i : Nat, 19 ≤ i → i ≤ 28 →
    current.readReg64 (.gpr (BitVec.ofNat 5 i)) = initial.readReg64 (.gpr (BitVec.ofNat 5 i))

def selected (s : State) : State :=
  ((lowered s).writeReg64 .x0 (BitVec.ofNat 64 ((s.readReg64 .x0).toNat - 240))).advancePC

private theorem write_same_gpr (s : State) (index : BitVec 5) :
    s.writeReg64 (.gpr index) (s.readReg64 (.gpr index)) = s := by
  by_cases special : index = 31#5
  · subst index
    rfl
  have notZero : (index == 31#5) = false := beq_eq_false_iff_ne.mpr special
  simp only [State.writeReg64, State.readReg64, notZero, Bool.false_eq_true, if_false]
  have registers : s.regs.write index (s.regs.read index) = s.regs := by
    cases s.regs with
    | mk regs =>
      simp only [RegFile.write, RegFile.read, RegFile.mk.injEq]
      funext r
      by_cases same : r = index <;> simp [same]
  rw [registers]

private theorem read_saved_reg (s : State) (i : Nat) (lower : 19 ≤ i) (upper : i ≤ 28) :
    (selected s).readReg64 (.gpr (BitVec.ofNat 5 i)) = s.readReg64 (.gpr (BitVec.ofNat 5 i)) := by
  have ne : (BitVec.ofNat 5 i) ≠ 0#5 := by
    intro eq
    have n := congrArg BitVec.toNat eq
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (show i < 2 ^ 5 by omega)] at n
    change i = 0 at n
    omega
  simp only [selected, lowered, State.readReg64, State.advancePC, State.setPState,
    State.writeReg64, RegFile.read, RegFile.write]
  simp [ne]

theorem adjustments {s c : State} (entry : Entry s) (post : AfterCall s c) :
    Replay s.pc (continuation s) c [⟨s.pc + 36, none, none⟩, ⟨s.pc + 40, none, none⟩] (selected c) := by
  have image := caller_image_after_pushes entry (bytes := savedBytes s 6) (by rw [saved_length]; decide)
  have pc : c.pc = s.pc + 36 := post.returned
  have subtract : (program s.pc).evalInst instructions[9]! c = lowered c := subtract_240 s.pc c
  have select : (program s.pc).evalInst instructions[10]! (lowered c) = selected c := select_bucket s.pc c
  have loweredPC : (lowered c).pc = s.pc + 40 := by
    change c.pc + 4 = _
    rw [pc, BitVec.add_assoc]
    rfl
  have startImage : ImageLoaded s.pc c.mem := post.memory.symm ▸ image
  have first := retire_at (current := c) entry 9 startImage post.running pc subtract
  have second := retire_at (current := lowered c) entry 10 startImage post.running loweredPC select
  change Replay s.pc (continuation s) c [Access.mk c.pc none none] (lowered c) at first
  change Replay s.pc (continuation s) (lowered c) [Access.mk (lowered c).pc none none] (selected c) at second
  rw [pc] at first
  rw [loweredPC] at second
  exact first.append second

def resetPairPC (base : Address) (s : State) (n : Nat) : State :=
  s.setPC (base + BitVec.ofNat 64 (44 + 4 * n))

private theorem restore_instruction (n : Nat) (inside : n < 5) :
    instructions[11 + n]! = .ldp .W64 false (saveOrder (5 - n)).1 (saveOrder (5 - n)).2
      (.Offset .sp (BitVec.ofNat 64 (16 * (5 - n)))) := by
  have finite : n = 0 ∨ n = 1 ∨ n = 2 ∨ n = 3 ∨ n = 4 := by omega
  rcases finite with rfl | rfl | rfl | rfl | rfl <;> rfl

private theorem restore_values {s c : State} (post : AfterCall s c) (n : Nat) (inside : n < 5) :
    (resetPairPC s.pc (selected c) n).readReg64 (saveOrder (5 - n)).1 = s.readReg64 (saveOrder (5 - n)).1 ∧
    (resetPairPC s.pc (selected c) n).readReg64 (saveOrder (5 - n)).2 = s.readReg64 (saveOrder (5 - n)).2 := by
  have kept (i : Nat) (lower : 19 ≤ i) (upper : i ≤ 28) :
      (resetPairPC s.pc (selected c) n).readReg64 (.gpr (BitVec.ofNat 5 i)) =
        s.readReg64 (.gpr (BitVec.ofNat 5 i)) :=
    (read_saved_reg c i lower upper).trans (post.saved i lower upper)
  have finite : n = 0 ∨ n = 1 ∨ n = 2 ∨ n = 3 ∨ n = 4 := by omega
  rcases finite with rfl | rfl | rfl | rfl | rfl
  · exact ⟨kept 27 (by decide) (by decide), kept 28 (by decide) (by decide)⟩
  · exact ⟨kept 25 (by decide) (by decide), kept 26 (by decide) (by decide)⟩
  · exact ⟨kept 23 (by decide) (by decide), kept 24 (by decide) (by decide)⟩
  · exact ⟨kept 21 (by decide) (by decide), kept 22 (by decide) (by decide)⟩
  · exact ⟨kept 19 (by decide) (by decide), kept 20 (by decide) (by decide)⟩

private theorem restore_same (s : State) (n : Nat) (inside : n < 5) :
    (s.writeReg64 (saveOrder (5 - n)).1 (s.readReg64 (saveOrder (5 - n)).1)).writeReg64
      (saveOrder (5 - n)).2 (s.readReg64 (saveOrder (5 - n)).2) = s := by
  have finite : n = 0 ∨ n = 1 ∨ n = 2 ∨ n = 3 ∨ n = 4 := by omega
  rcases finite with rfl | rfl | rfl | rfl | rfl <;>
    simp only [saveOrder, write_same_gpr]

set_option maxHeartbeats 1500000 in
theorem restore_next {s c : State} (entry : Entry s) (post : AfterCall s c)
    (n : Nat) (inside : n < 5) :
    Replay s.pc (continuation s) (resetPairPC s.pc (selected c) n)
      [⟨s.pc + BitVec.ofNat 64 (44 + 4 * n), some (slot (stack s).base (2 * (5 - n)), 16), none⟩]
      (resetPairPC s.pc (selected c) (n + 1)) := by
  let u := resetPairPC s.pc (selected c) n
  let k := 5 - n
  let i : Fin 18 := ⟨11 + n, by omega⟩
  have mem : u.mem = s.mem.writeBytes (stack s).base (savedBytes s 6) := post.memory
  have spine : u.sp = (stack s).base := post.stackPointer
  have aligned : u.spAligned = true := sp_aligned (by rw [spine]; exact stack_aligned entry)
  have loaded : ImageLoaded s.pc u.mem := by
    rw [mem]
    exact caller_image_after_pushes entry (by rw [saved_length]; decide)
  have rewriteAddr : u.sp + BitVec.ofNat 64 (16 * k) = slot (stack s).base (2 * k) := by
    rw [spine, slot, show 16 * k = 8 * (2 * k) by omega]
  have left : u.mem.canRead (u.sp + BitVec.ofNat 64 (16 * k)) 8 = true := by
    rw [mem, rewriteAddr]
    exact saved_readable entry 6 (k := 2 * k) (by dsimp [k]; omega)
  have right : u.mem.canRead (u.sp + BitVec.ofNat 64 (16 * k) + 8) 8 = true := by
    rw [mem, rewriteAddr]
    change (s.mem.writeBytes (stack s).base (savedBytes s 6)).canRead (slot (stack s).base (2 * k) + 8#64) 8 = true
    rw [slot_second]
    exact saved_readable entry 6 (k := 2 * k + 1) (by dsimp [k]; omega)
  have executed : (program s.pc).evalInst instructions[i.val]! u = resetPairPC s.pc (selected c) (n + 1) := by
    change (program s.pc).evalInst instructions[11 + n]! u = _
    rw [restore_instruction n inside, load_offset _ _ _ _ _ aligned left right]
    unfold loadPair
    rw [mem, rewriteAddr]
    change ((u.writeReg64 (saveOrder k).1 ((s.mem.writeBytes (stack s).base (savedBytes s 6)).read64
      (slot (stack s).base (2 * k)))).writeReg64 (saveOrder k).2
      ((s.mem.writeBytes (stack s).base (savedBytes s 6)).read64 (slot (stack s).base (2 * k) + 8#64))).advancePC = _
    rw [slot_second]
    obtain ⟨a, b⟩ := saved_pair s 6 (by decide) (k := k) (by dsimp [k]; omega)
    obtain ⟨a', b'⟩ := restore_values post n inside
    rw [a, b, ← a', ← b', restore_same u n inside]
    have pc : s.pc + BitVec.ofNat 64 (44 + 4 * n) + 4#64 = s.pc + BitVec.ofNat 64 (44 + 4 * (n + 1)) := by
      rw [BitVec.add_assoc]
      change s.pc + (BitVec.ofNat 64 (44 + 4 * n) + BitVec.ofNat 64 4) = _
      rw [← BitVec.ofNat_add, show 44 + 4 * n + 4 = 44 + 4 * (n + 1) by omega]
    simp only [u, resetPairPC, State.setPC, State.advancePC, pc]
  have pc : u.pc = s.pc + BitVec.ofNat 64 (4 * i.val) := by
    change s.pc + BitVec.ofNat 64 (44 + 4 * n) = s.pc + BitVec.ofNat 64 (4 * (11 + n))
    rw [show 44 + 4 * n = 4 * (11 + n) by omega]
  have fetched := retire_at (current := u) entry i loaded post.running pc executed
  change Replay s.pc (continuation s) u [observe u instructions[11 + n]!] _ at fetched
  rw [restore_instruction n inside] at fetched
  have observed : observe u (.ldp .W64 false (saveOrder k).1 (saveOrder k).2 (.Offset .sp (BitVec.ofNat 64 (16 * k)))) =
      ⟨s.pc + BitVec.ofNat 64 (44 + 4 * n), some (slot (stack s).base (2 * k), 16), none⟩ := by
    change Access.mk _ (some (u.sp + BitVec.ofNat 64 (16 * k), 16)) none = _
    rw [rewriteAddr]
    rfl
  rwa [observed] at fetched

def restorationEvent (s : State) (n : Nat) : Access :=
  ⟨s.pc + BitVec.ofNat 64 (44 + 4 * n), some (slot (stack s).base (2 * (5 - n)), 16), none⟩

def restorationTrace (s : State) : List Access :=
  [restorationEvent s 0, restorationEvent s 1, restorationEvent s 2,
   restorationEvent s 3, restorationEvent s 4]

theorem restore_five {s c : State} (entry : Entry s) (post : AfterCall s c) :
    Replay s.pc (continuation s) (selected c) (restorationTrace s) (resetPairPC s.pc (selected c) 5) := by
  have start : selected c = resetPairPC s.pc (selected c) 0 := by
    have pc : (selected c).pc = s.pc + 44 := by
      change c.pc + 4 + 4 = s.pc + 44
      rw [post.returned]
      change s.pc + 36 + 4 + 4 = s.pc + 44
      rw [BitVec.add_assoc, BitVec.add_assoc]
      rfl
    unfold resetPairPC
    change selected c = (selected c).setPC (s.pc + 44)
    rw [← pc]
    cases selected c <;> rfl
  rw [start]
  exact (restore_next entry post 0 (by decide)).append
    ((restore_next entry post 1 (by decide)).append
    ((restore_next entry post 2 (by decide)).append
    ((restore_next entry post 3 (by decide)).append
      (restore_next entry post 4 (by decide)))))

def restored (s c : State) : State :=
  let frame := ((selected c).writeReg64 .sp s.sp).writeReg64 (.gpr 29) (s.readReg64 (.gpr 29))
  (frame.writeReg64 .lr (continuation s)).setPC (s.pc + 68)

def finished (s c : State) : State := (restored s c).setPC (continuation s)

def returnTrace (s : State) : List Access :=
  [⟨s.pc + 64, some ((stack s).base, 16), none⟩, ⟨s.pc + 68, none, none⟩]

set_option maxHeartbeats 500000 in
theorem restore_return {s c : State} (entry : Entry s) (post : AfterCall s c) :
    Replay s.pc (continuation s) (resetPairPC s.pc (selected c) 5) (returnTrace s) (finished s c) := by
  let u := resetPairPC s.pc (selected c) 5
  have mem : u.mem = s.mem.writeBytes (stack s).base (savedBytes s 6) := post.memory
  have spine : u.sp = (stack s).base := post.stackPointer
  have aligned : u.spAligned = true := sp_aligned (by rw [spine]; exact stack_aligned entry)
  have image := caller_image_after_pushes entry (bytes := savedBytes s 6) (by rw [saved_length]; decide)
  have loaded : ImageLoaded s.pc u.mem := mem.symm ▸ image
  have slot0 : slot (stack s).base 0 = (stack s).base := BitVec.add_zero _
  have slot1 : slot (stack s).base 1 = (stack s).base + 8#64 := rfl
  have left : u.mem.canRead u.sp 8 = true := by
    have grant := saved_readable entry 6 (k := 0) (by decide)
    rw [slot0] at grant
    rw [mem, spine]
    exact grant
  have right : u.mem.canRead (u.sp + 8) 8 = true := by
    have grant := saved_readable entry 6 (k := 1) (by decide)
    rw [slot1] at grant
    rw [mem, spine]
    exact grant
  have restore : (program s.pc).evalInst instructions[16]! u = restored s c := by
    change (program s.pc).evalInst (.ldp .W64 false (.gpr 29) .lr (.PostIndex .sp 96)) u = _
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
    rw [mem, spine, fp, lr]
    have popped : (stack s).base + 96#64 = s.sp := by
      change s.sp - 96#64 + 96#64 = s.sp
      rw [BitVec.sub_eq_add_neg, BitVec.add_assoc, show -96#64 + 96#64 = 0#64 by decide, BitVec.add_zero]
    rw [popped]
    have pc : (s.pc + 64#64) + 4#64 = s.pc + 68#64 := by rw [BitVec.add_assoc]; rfl
    simp only [u, resetPairPC, restored, State.advancePC, State.setPC, State.writeReg64, pc]
    rfl
  have restoredImage : ImageLoaded s.pc (restored s c).mem := post.memory.symm ▸ image
  have branch : (program s.pc).evalInst instructions[17]! (restored s c) = finished s c := by
    change (restored s c).setPC ((restored s c).readReg64 .lr) = _
    rfl
  have first := retire_at (current := u) entry 16 loaded post.running rfl restore
  have second := retire_at (current := restored s c) entry 17 restoredImage post.running rfl branch
  change Replay s.pc (continuation s) u [⟨s.pc + 64, some (u.sp, 16), none⟩] (restored s c) at first
  rw [spine] at first
  exact first.append second

end Discv5.Bucket.ARM64
