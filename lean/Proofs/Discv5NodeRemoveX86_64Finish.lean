import Proofs.Discv5NodeRemoveX86_64Prologue

namespace Discv5.Model.NodeRemove.X86_64
open X86 Discv5.Baseline
open Discv5.Reference.NodeRemove (promoteStores)

def finishTrace (base sScratch sp : Address) (winner : Option Address) : List Observation :=
  noAccess base [23, 24] ++
    (match winner with
    | none => []
    | some a =>
      [(sitePC base 25, some (.write (a + 104) 1)),
       (sitePC base 26, some (.write (a + 106) 1)),
       (sitePC base 27, some (.write (a + 107) 1)),
       (sitePC base 28, some (.read (sScratch + 24) 8)),
       (sitePC base 29, some (.write (a + 128) 8))]) ++
    [(sitePC base 30, some (.returnWord sp))]

theorem return_at {base : Address} {s : Cpu} (start : Cursor base 30 s)
    (safe : canonical (continuation s) = true) :
    FramedReplay base s [(sitePC base 30, some (.returnWord s.regs.rsp))] (retire 30 s) ∧
      (retire 30 s).rip = continuation s ∧ (retire 30 s).regs.rsp = s.regs.rsp + 8#64 ∧
      (retire 30 s).mem = s.mem := by
  have effect : Effect s (retire 30 s) {s.regs with rsp := s.regs.rsp + 8} (continuation s) :=
    return_effect s start.live safe
  have resumed : (retire 30 s).regs.rsp = s.regs.rsp + 8#64 := congrArg Regs.rsp effect.registers
  exact ⟨at_observation start effect.frame rfl (fun a _ => by rw [effect.memory]) ⟨rfl, resumed⟩,
    effect.pc, resumed, effect.memory⟩

structure PromotionLayout (base sScratch sp a : Address) : Prop where
  marker : StoreSeparate base (a + 104#64) 1
  live : StoreSeparate base (a + 106#64) 1
  fails : StoreSeparate base (a + 107#64) 1
  check : StoreSeparate base (a + 128#64) 8
  nowSeparate : ∀ j < 8, ∀ k, (k = 104 ∨ k = 106 ∨ k = 107) →
    sScratch + 24#64 + BitVec.ofNat 64 j ≠ a + BitVec.ofNat 64 k
  stackSeparate : ∀ j < 8, ∀ k, (k = 104 ∨ k = 106 ∨ k = 107 ∨ 128 ≤ k ∧ k < 136) →
    sp + BitVec.ofNat 64 j ≠ a + BitVec.ofNat 64 k

set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
theorem promote_finish {base a : Address} {s : Cpu}
    (start : Cursor base 25 s) (selected : s.regs.r10 = a)
    (layout : PromotionLayout base (scratch s) s.regs.rsp a)
    (safeReturn : canonical (continuation s) = true) :
    ∃ t, FramedReplay base s (finishTrace base (scratch s) s.regs.rsp (some a)).tail.tail t ∧
      t.rip = continuation s ∧ t.regs.rsp = s.regs.rsp + 8#64 ∧
      t.mem = (promoteStores a (currentTime s)).foldl applyStore s.mem := by
  let u := retire 25 s
  have eu := site25 s start.live
  have p25 := start.store (next := 26) (size := .b) (width := 5) eu rfl (observe25 s)
    (selected.symm ▸ layout.marker)
  have u10 : u.regs.r10 = a := by rw [eu.registers]; exact selected
  have um : u.mem = s.mem.write (a + 104#64) 1 := by
    rw [eu.written, selected]
    exact write_byte _ _ 1
  let v := retire 26 u
  have sv : Cursor base 26 u := p25.2
  have ev := site26 u sv.live
  have p26 := sv.store (next := 27) (size := .b) (width := 5) ev rfl (observe26 u)
    (u10.symm ▸ layout.live)
  have v10 : v.regs.r10 = a := by rw [ev.registers]; exact u10
  have vm : v.mem = u.mem.write (a + 106#64) 0 := by
    rw [ev.written, u10]
    exact write_byte _ _ 0
  let w := retire 27 v
  have sw : Cursor base 27 v := p26.2
  have ew := site27 v sw.live
  have p27 := sw.store (next := 28) (size := .b) (width := 5) ew rfl (observe27 v)
    (v10.symm ▸ layout.fails)
  have w10 : w.regs.r10 = a := by rw [ew.registers]; exact v10
  have wm : w.mem = v.mem.write (a + 107#64) 0 := by
    rw [ew.written, v10]
    exact write_byte _ _ 0
  have ws : scratch w = scratch s := (p25.1.trans (p26.1.trans p27.1)).kept.scratch_same
  have now : currentTime w = currentTime s := by
    unfold currentTime
    rw [ws, wm, vm, um,
      readWord_writeByte_outside _ _ _ _ (fun j h => layout.nowSeparate j h 107 (.inr (.inr rfl))),
      readWord_writeByte_outside _ _ _ _ (fun j h => layout.nowSeparate j h 106 (.inr (.inl rfl))),
      readWord_writeByte_outside _ _ _ _ (fun j h => layout.nowSeparate j h 104 (.inl rfl))]
  let x := retire 28 w
  have sx : Cursor base 28 w := p27.2
  have ex := site28 w sx.live
  have event28 : observe (instructionAt 28) w = (w.rip, some (.read (scratch s + 24#64) 8)) := by
    change scratch w = scratch s at ws
    rw [observe28]
    change (w.rip, some (Access.read (scratch w + 24#64) 8)) = _
    rw [ws]
  have p28 := sx.readOrCompute (next := 29) (width := 4) ex rfl event28
  have x10 : x.regs.r10 = a := by rw [ex.registers]; exact w10
  have x0 : x.regs.rax = currentTime s := by rw [ex.registers]; exact now
  let y := retire 29 x
  have sy : Cursor base 29 x := p28.2
  have ey := site29 x sy.live
  have p29 := sy.store (next := 30) (size := .q) (width := 7) ey rfl (observe29 x)
    (x10.symm ▸ layout.check)
  have ym : y.mem = w.mem.writeSize .q (a + 128#64) (currentTime s) := by
    rw [ey.written, ex.memory, x10, x0]
    rfl
  have ysp : y.regs.rsp = s.regs.rsp := by
    rw [ey.registers, ex.registers, ew.registers, ev.registers, eu.registers]
  have wordStable : y.mem.readSize .q s.regs.rsp = s.mem.readSize .q s.regs.rsp := by
    rw [ym, readWord_writeWord_outside _ _ _ _ ?_, wm, vm, um,
      readWord_writeByte_outside _ _ _ _ (fun j h => layout.stackSeparate j h 107 (.inr (.inr (.inl rfl)))),
      readWord_writeByte_outside _ _ _ _ (fun j h => layout.stackSeparate j h 106 (.inr (.inl rfl))),
      readWord_writeByte_outside _ _ _ _ (fun j h => layout.stackSeparate j h 104 (.inl rfl))]
    intro j hj k hk
    rw [BitVec.add_assoc, show 128#64 = BitVec.ofNat 64 128 from rfl, ← BitVec.ofNat_add]
    exact (layout.stackSeparate j hj (128 + k) (.inr (.inr (.inr (by omega))))).symm
  have target : continuation y = continuation s := by
    unfold continuation
    rw [ysp, wordStable]
  obtain ⟨p30, finalPC, finalSP, finalMem⟩ := return_at p29.2 (target.symm ▸ safeReturn)
  change FramedReplay base y [(sitePC base 30, some (.returnWord y.regs.rsp))] (retire 30 y) at p30
  rw [ysp] at p30
  refine ⟨retire 30 y, ?_, finalPC.trans target, finalSP.trans (congrArg (· + 8#64) ysp), ?_⟩
  · simpa [finishTrace, noAccess, selected, u10, v10, x10] using
      p25.1.trans (p26.1.trans (p27.1.trans (p28.1.trans (p29.1.trans p30))))
  · rw [finalMem, ym, wm, vm, um]
    rfl

end Discv5.Model.NodeRemove.X86_64
