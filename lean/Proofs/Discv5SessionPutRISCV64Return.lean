import Proofs.Discv5SessionPutRISCV64Restore
import Proofs.Discv5BucketRISCV64Adjust

namespace Discv5.SessionPut.RISCV64

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM
open Discv5.LogDistance.RISCV64 (Machine link)
open Discv5.Bucket.RISCV64 (Placement savedGpr saved_put put_replace)
open Discv5.StoreBE.RISCV64 (patchRAM)
open Discv5.SessionFind.RISCV64 (executeScalar)

theorem patch_jalr {p : Placement} {initial s : Machine} {base phys address resume : Address}
    (entry : Entry p initial base) (frame : ObserveFrame p initial s)
    (peer : Peer p initial base phys) (value : BitVec 8)
    (returnAddress : s.regs.get? .x1 = some address)
    (next : s.regs.get? .nextPC = some resume)
    (aligned : Sail.BitVec.access address 0 = 0#1) :
    (executeScalar (.JALR (0, .Regidx 1, .Regidx 0))).run (patchRAM s phys value) =
      .ok (.Retire_Success ()) (patchRAM (put s .nextPC address) phys value) := by
  have patchEntry := patch_entry entry peer value
  obtain ⟨compressed, pads⟩ := patchEntry.platform.profile _ (frame.patch_peer entry peer value).1.1
  exact run_link_return _ address resume returnAddress next aligned compressed pads

structure Returned (p : Placement) (s : Machine) (base : Address) (u t : Machine) : Prop where
  frame : ObserveFrame p s t
  pc : t.regs.get? .PC = some (link s)
  result : t.regs.get? .x10 = some (SelectedAddress p s)
  stack : t.regs.get? .x2 = s.regs.get? .x2
  saved : ∀ i < 13, savedGpr t i = savedGpr s i
  memory : t.mem = u.mem

def popTrace (s : Machine) (base : Address) : List Access :=
  [event base 57] ++ restoreTrace s base 11 (by decide) ++ [event base 69]

def returnTrace (s : Machine) (base : Address) : List Access :=
  popTrace s base ++ [event base 70]

private structure Popped (p : Placement) (s : Machine) (base : Address) (u t : Machine) : Prop where
  cursor : Cursor p s base 70 t
  result : t.regs.get? .x10 = some (SelectedAddress p s)
  stack : t.regs.get? .x2 = s.regs.get? .x2
  saved : ∀ i < 13, savedGpr t i = savedGpr s i
  memory : t.mem = u.mem

private theorem advance_memory (base : Address) (i j : Index) (s : Machine)
    (r : Register) (value : RegisterType r) :
    (writeAdvance base i j s r value).mem = s.mem := rfl

private theorem pop_stack {p : Placement} {s u : Machine} {base : Address}
    (entry : Entry p s base) (payload : PayloadWritten p s base u) :
    ∃ t trace, PatchSegment p s base u trace t ∧ trace.length = 13 ∧ GrantedTrace p s base trace ∧
      trace = popTrace s base ∧ Popped p s base u t := by
  let first := prepared base 57 u
  have row : first.regs.get? .x21 = some (SelectedAddress p s) :=
    (read_put_other _ _ _ _ (by decide)).trans payload.context.row
  have value : (rX_bits (.Regidx 21)).run first = .ok (SelectedAddress p s) first := by
    simp [rX_bits, rX, Sail.BitVec.toNatInt, regval_from_reg, run_read first .x21 _ row]
  obtain ⟨putResult, afterResult⟩ := payload.cursor.moveAt (j := 58) entry .x10 (SelectedAddress p s)
    rfl (by decide) (.Regidx 21) (.Regidx 10) (SelectedAddress p s) value rfl rfl rfl
  let moved := writeAdvance base 57 58 u .x10 (SelectedAddress p s)
  have context : WriteContext p s base moved := payload.context.advance .x10 _ rfl
  obtain ⟨restores, restore, nload, restoreGrant, restoreEq⟩ := restore_run entry afterResult context 11 (by decide)
  let restored := restoreState s moved base 11
  have afterRestore : Cursor p s base 69 restored := restore_cursor afterResult 11 (by decide)
  let beforePop := prepared base 69 restored
  have stack : beforePop.regs.get? .x2 = some (localStack s).base :=
    (read_put_other _ _ _ _ (by decide)).trans ((restored_same s moved base 11 .x2 (.inl rfl)).trans context.stack)
  have stackValue : (rX_bits (.Regidx 2)).run beforePop = .ok (localStack s).base beforePop := by
    simp [rX_bits, rX, Sail.BitVec.toNatInt, regval_from_reg, run_read beforePop .x2 _ stack]
  have restoredSP : (localStack s).base + (112 : BitVec 12).signExtend 64 = stackPointer s :=
    BitVec.sub_add_cancel _ _
  obtain ⟨pop, afterPop⟩ := afterRestore.addAt (j := 70) entry .x2 (stackPointer s) rfl (by decide)
    (.Regidx 2) (.Regidx 2) (localStack s).base 112 stackValue (by rw [restoredSP]; rfl) rfl rfl
  let popped := writeAdvance base 69 70 restored .x2 (stackPointer s)
  have saved (i : Nat) (fit : i < 13) : savedGpr popped i = savedGpr s i := by
    unfold popped writeAdvance prepared
    rw [saved_put .PC _ _ (.inl rfl), saved_put .x2 _ _ (.inr (.inr rfl)),
      saved_put .nextPC _ _ (.inr (.inl rfl))]
    exact restored_all entry context i fit
  refine ⟨popped, _, (putResult.append restore).append pop, ?_, ?_, ?_, afterPop, ?_, ?_, saved, ?_⟩
  · simp only [List.length_append, List.length_singleton, nload]
  · exact ((grant_pure entry 57 rfl rfl).append restoreGrant).append (grant_pure entry 69 rfl rfl)
  · rw [restoreEq]
    rfl
  · unfold popped writeAdvance prepared
    repeat rw [read_put_other _ _ _ _ (by decide)]
    rw [restored_same s moved base 11 .x10 (.inr rfl)]
    exact (read_put_other _ _ _ _ (by decide)).trans (read_put _ _ _)
  · unfold popped writeAdvance
    rw [read_put_other _ _ _ _ (by decide), read_put, entry.stackReg]
  · exact (advance_memory base 69 70 restored .x2 (stackPointer s)).trans
      ((restored_memory s moved base 11).trans (advance_memory base 57 58 u .x10 (SelectedAddress p s)))

theorem return_with_selection {p : Placement} {s u : Machine} {base : Address}
    (entry : Entry p s base) (payload : PayloadWritten p s base u) :
    ∃ t trace, PatchSegment p s base u trace t ∧ trace.length = 14 ∧ GrantedTrace p s base trace ∧
      trace = returnTrace s base ∧ Returned p s base u t := by
  obtain ⟨popped, trace, prefixRun, count, grants, traceEq, done⟩ := pop_stack entry payload
  have afterPop := done.cursor
  have ra : popped.regs.get? .x1 = some (link s) := (done.saved 0 (by decide)).trans entry.linkReg
  let beforeReturn := prepared base 70 popped
  have ra' : beforeReturn.regs.get? .x1 = some (link s) :=
    (read_put_other _ _ _ _ (by decide)).trans ra
  obtain ⟨compressed, noLandingPad⟩ := entry.platform.profile beforeReturn afterPop.preparedFrame.1.1
  have native := run_link_return beforeReturn (link s) (fall base 70) ra' (read_put _ _ _)
    (halfword_aligned_of_toNat _ entry.linkAligned) compressed noLandingPad
  have effect : (executeScalar (siteAt 70).scalar).run beforeReturn =
      .ok (.Retire_Success ()) (put popped .nextPC (link s)) := by
    change (execute_JALR 0 (.Regidx 1) (.Regidx 0)).run beforeReturn = _
    simpa only [beforeReturn, prepared, put_replace] using native
  have finalPC : (put popped .nextPC (link s)).regs.get? .nextPC = some (link s) := read_put _ _ _
  have last := PatchSegment.one (retire_at entry afterPop.frame (site_mem 70) afterPop.pc effect finalPC)
    (fun phys value peer => by
      apply patch_parent_retirement entry afterPop.frame peer value (site_mem 70) afterPop.pc _ finalPC
      have patch := patch_jalr entry afterPop.preparedFrame peer value ra' (read_put _ _ _)
        (halfword_aligned_of_toNat _ entry.linkAligned)
      simpa only [beforeReturn, prepared, put_replace] using patch)
  refine ⟨jumpTo popped (link s), _, prefixRun.append last, ?_,
    grants.append (grant_pure entry 70 rfl rfl), ?_, ?_⟩
  · simp only [List.length_append, List.length_singleton, count]
  · rw [traceEq]
    rfl
  refine ⟨(afterPop.frame.put .nextPC _ rfl).put .PC _ rfl, read_put _ _ _, ?_, ?_, ?_, done.memory⟩
  · unfold jumpTo
    rw [read_put_other _ _ _ _ (by decide), read_put_other _ _ _ _ (by decide)]
    exact done.result
  · unfold jumpTo
    rw [read_put_other _ _ _ _ (by decide), read_put_other _ _ _ _ (by decide)]
    exact done.stack
  · intro i fit
    unfold jumpTo
    rw [saved_put .PC _ _ (.inl rfl), saved_put .nextPC _ _ (.inr (.inl rfl))]
    exact done.saved i fit

end Discv5.SessionPut.RISCV64
