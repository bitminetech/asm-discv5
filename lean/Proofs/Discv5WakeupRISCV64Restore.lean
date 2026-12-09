import Proofs.Discv5WakeupRISCV64Invoke

namespace Discv5.Wakeup.RISCV64

open LeanRV64D Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM
open Discv5.LogDistance.RISCV64 (Machine link)
open Discv5.Bucket.RISCV64 (Placement stack stackPointer)

set_option maxRecDepth 18000
set_option maxHeartbeats 5000000
set_option linter.unusedSimpArgs false

theorem Saved.pop {p : Placement} {initial s : Machine} {base : Address} (save : Saved)
    (entry : FrameEntry p initial base) (cursor : Cursor p initial base save.restore s)
    (sp : Gpr.read s .sp = some (stack initial).base) :
    let t := writeAdvance base save.restore s save.reg (readWord p s (save.address initial)) (sitePC base save.restored)
    Replay base (Discv5.LogDistance.RISCV64.link initial) s [event base save.restore (save.address initial)] t ∧ Cursor p initial base save.restored t := by
  have address : (stack initial).base + (BitVec.ofNat 12 save.offset).signExtend 64 = save.address initial := by
    cases save <;> rfl
  obtain ⟨span, aligned⟩ := saved_span entry save
  have atSP : datum s (.Regidx (.sp : Gpr).number) = (stack initial).base := by
    simp [datum, Gpr.number, Gpr.read] at sp ⊢
    rw [sp]
    rfl
  have step := cursor.wordAt (j:=save.restored) entry save.reg .sp (stack initial).base (BitVec.ofNat 12 save.offset)
    ((Gpr.read_prepared _ _ _ _).trans sp) (by cases save <;> rfl) (by cases save <;> rfl) atSP
    (.inl (address.symm ▸ span)) (address.symm ▸ aligned)
  rw [address] at step
  exact step

def popped (p : Placement) (base : Address) (initial current : Machine) (save : Saved) : Machine :=
  writeAdvance base save.restore current save.reg (readWord p current (save.address initial)) (sitePC base save.restored)

theorem pop_mem (p : Placement) (base : Address) (initial current : Machine) (save : Saved) :
    (popped p base initial current save).mem = current.mem := advance_mem _ _ _ _ _ _

theorem pop_read_other (p : Placement) (base : Address) (initial current : Machine) (save : Saved)
    (reg : Gpr) (different : reg ≠ save.reg) :
    reg.read (popped p base initial current save) = reg.read current :=
  Gpr.read_other _ _ _ _ _ _ _ different

theorem pop_read (p : Placement) (base : Address) (initial current : Machine) (save : Saved) :
    save.reg.read (popped p base initial current save) = some (readWord p current (save.address initial)) := by
  exact Gpr.read_result _ _ _ _ _ _ (by cases save <;> decide)

theorem restore_frame {p : Placement} {initial s : Machine} {base : Address}
    (entry : FrameEntry p initial base) (cursor : Cursor p initial base 36 s)
    (sp : Gpr.read s .sp = some (stack initial).base) :
    ∃ t, Replay base (link initial) s
      [event base 36 (Saved.link.address initial), event base 37 (Saved.minimum.address initial),
       event base 38 (Saved.state.address initial), event base 39 (Saved.scratch.address initial), event base 40] t ∧
      Cursor p initial base 41 t ∧ Gpr.read t .ra = some (readWord p s (Saved.link.address initial)) ∧
      Gpr.read t .s0 = some (readWord p s (Saved.minimum.address initial)) ∧
      Gpr.read t .s1 = some (readWord p s (Saved.state.address initial)) ∧
      Gpr.read t .s10 = some (readWord p s (Saved.scratch.address initial)) ∧
      Gpr.read t .sp = some (stackPointer initial) ∧ t.mem = s.mem ∧
      ∀ reg : Gpr, reg ≠ .ra → reg ≠ .s0 → reg ≠ .s1 → reg ≠ .s10 → reg ≠ .sp → reg.read t = reg.read s := by
  obtain ⟨first, at37⟩ := Saved.link.pop entry cursor sp
  let a := popped p base initial s .link
  have asp : Gpr.read a .sp = some (stack initial).base := (pop_read_other _ _ _ _ _ _ (by decide)).trans sp
  obtain ⟨second, at38⟩ := Saved.minimum.pop entry at37 asp
  let b := popped p base initial a .minimum
  have bsp : Gpr.read b .sp = some (stack initial).base := (pop_read_other _ _ _ _ _ _ (by decide)).trans asp
  obtain ⟨third, at39⟩ := Saved.state.pop entry at38 bsp
  let c := popped p base initial b .state
  have csp : Gpr.read c .sp = some (stack initial).base := (pop_read_other _ _ _ _ _ _ (by decide)).trans bsp
  obtain ⟨fourth, at40⟩ := Saved.scratch.pop entry at39 csp
  let d := popped p base initial c .scratch
  have dsp : Gpr.read d .sp = some (stack initial).base := (pop_read_other _ _ _ _ _ _ (by decide)).trans csp
  obtain ⟨fifth, done⟩ := at40.addAt (j:=41) entry .sp .sp (stack initial).base 112
    ((Gpr.read_prepared _ _ _ _).trans dsp) rfl rfl
  have stackBack : (stack initial).base + (112 : BitVec 12).signExtend 64 = stackPointer initial := by
    change stackPointer initial - 112#64 + 112#64 = stackPointer initial
    exact BitVec.sub_add_cancel _ _
  rw [stackBack] at fifth done
  let t := writeAdvance base 40 d .sp (stackPointer initial) (sitePC base 41)
  have memoryA : a.mem = s.mem := pop_mem _ _ _ _ _
  have memoryB : b.mem = s.mem := (pop_mem _ _ _ _ _).trans memoryA
  have memoryC : c.mem = s.mem := (pop_mem _ _ _ _ _).trans memoryB
  have readSame (x : Machine) (mem : x.mem = s.mem) (address : Address) : readWord p x address = readWord p s address := by
    simp [readWord, Discv5.Action.RISCV64.readWord, same_view mem]
  refine ⟨t, first.append (second.append (third.append (fourth.append fifth))), done, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · unfold t d c b a
    rw [Gpr.read_other _ _ _ _ _ _ _ (by decide), pop_read_other _ _ _ _ _ _ (by decide),
      pop_read_other _ _ _ _ _ _ (by decide), pop_read_other _ _ _ _ _ _ (by decide)]
    exact pop_read _ _ _ _ _
  · unfold t d c b
    rw [Gpr.read_other _ _ _ _ _ _ _ (by decide), pop_read_other _ _ _ _ _ _ (by decide),
      pop_read_other _ _ _ _ _ _ (by decide)]
    exact (pop_read p base initial a .minimum).trans (congrArg some (readSame a memoryA _))
  · unfold t d c
    rw [Gpr.read_other _ _ _ _ _ _ _ (by decide), pop_read_other _ _ _ _ _ _ (by decide)]
    exact (pop_read p base initial b .state).trans (congrArg some (readSame b memoryB _))
  · unfold t d
    rw [Gpr.read_other _ _ _ _ _ _ _ (by decide)]
    exact (pop_read p base initial c .scratch).trans (congrArg some (readSame c memoryC _))
  · exact Gpr.read_result _ _ _ _ _ _ (by decide)
  · exact (advance_mem _ _ _ _ _ _).trans ((pop_mem _ _ _ _ _).trans memoryC)
  · intro reg linkReg minimum state scratchReg stackReg
    unfold t d c b a
    rw [Gpr.read_other _ _ _ _ _ _ _ stackReg, pop_read_other _ _ _ _ _ _ scratchReg,
      pop_read_other _ _ _ _ _ _ state, pop_read_other _ _ _ _ _ _ minimum,
      pop_read_other _ _ _ _ _ _ linkReg]

end Discv5.Wakeup.RISCV64
