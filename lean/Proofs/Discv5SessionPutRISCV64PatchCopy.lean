import Proofs.Discv5SessionPutRISCV64PatchSegment
import Equal.Discv5CopyRISCV64

namespace Discv5.SessionPut.RISCV64

open LeanRV64D
open Discv5.Baseline
open Discv5.LogDistance.RISCV64 (Machine link)
open Discv5.Bucket.RISCV64 (Placement)


private theorem copy_split {base : Address} {s t : Machine} {trace : List Discv5.Copy.RISCV64.Access}
    (run : Discv5.Copy.RISCV64.Retires base s trace t) (n : Nat) :
    ∃ middle, Discv5.Copy.RISCV64.Retires base s (trace.take n) middle ∧ Discv5.Copy.RISCV64.Retires base middle (trace.drop n) t := by
  induction run generalizing n with
  | done s => simp only [List.take_nil, List.drop_nil]; exact ⟨s, .done s, .done s⟩
  | next site member pc fetch decode retire kept rest ih =>
    cases n with
    | zero => exact ⟨_, .done _, .next site member pc fetch decode retire kept rest⟩
    | succ n =>
      obtain ⟨middle, before, after⟩ := ih n
      exact ⟨middle, .next site member pc fetch decode retire kept before, after⟩

theorem copy_segment {p : Placement} {initial s t : Machine} {base : Address}
    {events : List Discv5.Copy.RISCV64.Access}
    (entry : Discv5.Copy.RISCV64.Entry (copyPlacement p) (copyTarget base) s)
    (run : Discv5.Copy.RISCV64.Call (copyTarget base) s t events)
    (away : ∀ e ∈ events, e.pc ≠ link initial)
    (inputProtected : ∀ a, (Discv5.Copy.RISCV64.input s).Contains a → Readable p initial a)
    (outputProtected : ∀ i < (Discv5.Copy.RISCV64.output s).size, Writable p initial (Discv5.Copy.RISCV64.pointer s + BitVec.ofNat 64 i)) :
    PatchSegment p initial base s (events.map copyAccess) t := by
  refine ⟨lift_copy run.retires away, ?_⟩
  intro middle head tail order prefixRun phys value peer
  obtain ⟨mid, childPrefix, childSuffix⟩ := copy_split run.retires head.length
  have headEq : (events.take head.length).map copyAccess = head := by
    rw [List.map_take, order]
    exact List.take_left
  have tailEq : (events.drop head.length).map copyAccess = tail := by
    rw [List.map_drop, order]
    exact List.drop_left
  have prefixAway : ∀ e ∈ events.take head.length, e.pc ≠ link initial :=
    fun e listed => away e (List.mem_of_mem_take listed)
  have seen : Replay base (link initial) s head mid := headEq ▸ lift_copy childPrefix prefixAway
  have same := seen.same_end prefixRun
  subst middle
  have noOutput : ¬Discv5.Copy.RISCV64.outputBacking (copyPlacement p) s phys.toNat := by
    rintro ⟨i, hi, equal⟩
    exact peer.write _ (outputProtected i hi) (BitVec.eq_of_toNat_eq equal.symm)
  have patched := RISCV64.discv5_copy.equal.concurrency (copyPlacement p) (copyTarget base) s t events
    entry run mid (events.take head.length) (events.drop head.length) childPrefix childSuffix
    (List.take_append_drop ..).symm phys value peer.ordinary
    (fun a code => peer.code a (.inr (.inr (.inr code))))
    (fun a input => peer.read a (inputProtected a input)) noOutput
  have suffixAway : ∀ e ∈ events.drop head.length, e.pc ≠ link initial :=
    fun e listed => away e (List.mem_of_mem_drop listed)
  exact tailEq ▸ lift_copy patched suffixAway

end Discv5.SessionPut.RISCV64
