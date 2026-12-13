import ImportedProofs.Secp256k1Verify.RISCV64.SGate

namespace Discv5.Imported.Secp256k1Verify.RISCV64

open Crypto.RISCV64 (CPU Addr)
open Crypto.RISCV64.Linked (Replay)
open Crypto.HMACSHA256 (regionSlice_inside regionSlice_valid regionSlices_disjoint)
open Crypto.HMACSHA256.RISCV64 (frameSlot)
open Crypto.P256.ModPow.RISCV64 (read_word_of_agreement)
open Secp256k1LiftX (liftX)
open Secp256k1LiftX.RISCV64 (stepBound)

theorem Entry.frame_saved {s u t : CPU} (h : Entry s)
    (same : ∀ p, (saveArea s).Contains p → u.mem.cells p = t.mem.cells p)
    (held : ∀ i : Fin 13, t.mem.read64 (savedBase s + BitVec.ofNat 64 (8 * i.val)) =
      s.reg (frameSlot i.val).register) (i : Fin 13) :
    u.mem.read64 (savedBase s + BitVec.ofNat 64 (8 * i.val)) = s.reg (frameSlot i.val).register := by
  have extent := regionSlice_valid (stack s) 1824 104 h.stackRead.extent (by change _ ≤ 1936; decide)
  have word := read_word_of_agreement t.mem u.mem (saveArea s) extent same (8 * i.val)
    (by change _ ≤ 104; have bound := i.isLt; omega)
  rw [save_base] at word
  exact word.trans (held i)

theorem CallableEntry.reject_s {s : CPU} (c : CallableEntry s) (curve : CurveConstants s)
    (validKey : liftX (inputTag s) (inputX s) ≠ none) (nonzero : rValue s ≠ 0) (range : rValue s < order)
    (bad : sValue s = 0 ∨ halfOrder < sValue s) :
    ∃ u out events, Replay (images s.pc) s events out ∧ Finished s u out ∧
      out.mem.read64 (s.reg 13) = 0#64 ∧
      (∀ p, ¬ (stack s).Contains p → ¬ (destination s).Contains p → out.mem.cells p = s.mem.cells p) ∧
      events.length ≤ stepBound + 397 := by
  let h := c.geometry
  obtain ⟨t,u,lead,lifted,first,test,budget⟩ := c.r_gate curve validKey nonzero
  obtain ⟨v,middle,second,gates,count⟩ := h.s_gate curve first lifted test range
  have phase := first.append second
  have atPub : v.pc = s.pc + 0x70e#64 := by rw [gates.pc, if_pos bad]
  have fits : 1536 + 32 ≤ (stack s).bytes := by change _ ≤ 1936; decide
  have inside := regionSlice_inside (stack s) 1536 32 h.stackRead.extent fits
  have apart := regionSlices_disjoint (stack s) 1536 32 1824 104 h.stackRead.extent
    (by decide) (by change 1824+104 ≤ 1936; decide)
  have kept := h.frame_saved (fun p hit => gates.changes p (fun changed => apart p ⟨changed,hit⟩))
    (h.lift_return_saved lifted)
  obtain ⟨tail, done⟩ := h.publish_and_leave phase atPub gates.stack gates.output kept
  refine ⟨v, finished v, (lead ++ middle) ++ publishTrace v, phase.append tail, done,
    done.resultWord.trans gates.verdict, ?_, ?_⟩
  · intro p outsideStack outsideOutput
    rw [done.memory p outsideOutput, gates.changes p (fun changed => outsideStack (inside p changed))]
    exact h.lift_return_outside lifted p outsideStack
  · simp only [publishTrace, List.length_append, observations_length]
    change lead.length + middle.length + (2+15) ≤ stepBound + 397
    omega

end Discv5.Imported.Secp256k1Verify.RISCV64
