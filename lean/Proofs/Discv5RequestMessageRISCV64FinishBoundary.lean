import Proofs.Discv5RequestMessageRISCV64StableData
import Proofs.Discv5RequestMessageRISCV64Execute
import Requirements.Discv5MsgFinishRISCV64

namespace Discv5.RequestMessage.RISCV64

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM
open Discv5.LogDistance.RISCV64 (Machine link)
open Discv5.Bucket.RISCV64 (Placement view)

set_option maxRecDepth 4096

private theorem distinct_loans {p : Placement} {s : Machine} {base : Address} {r w : Region}
    (entry : Entry p s base) (rOwned : r ∈ owned s) (wOwned : w ∈ owned s) (apart : r.Disjoint w)
    {a b : Address} (ha : r.Contains a) (hb : w.Contains b) : p.physical a ≠ p.physical b := by
  intro equal
  have same := entry.platform.ownedDistinct a b ⟨r, rOwned, ha⟩ ⟨w, wOwned, hb⟩ equal
  exact apart a ha (same ▸ hb)

theorem finish_boundary {p : Placement} {initial child : Machine} {base : Address}
    (entry : Entry p initial base) (frame : Frame p initial child)
    (stackFits : MsgFinish.RISCV64.stack child = nested initial)
    (inFits : ∀ a, (MsgFinish.RISCV64.input child).Contains a → (temporary initial).Contains a)
    (outFits : ∀ a, (MsgFinish.RISCV64.output child).Contains a → (output initial).Contains a) :
    MsgFinish.RISCV64.Boundary p child (finishTarget base) := by
  have c1 : finishCode base ∈ code base := by simp [code]
  have c2 : headerCode base ∈ code base := by simp [code]
  have c3 : copyCode base ∈ code base := by simp [code]
  have temp : temporary initial ∈ owned initial := by simp [owned]
  have out : output initial ∈ owned initial := by simp [owned]
  have nest : nested initial ∈ owned initial := by simp [owned]
  have tempOut : (temporary initial).Disjoint (output initial) := by
    have h := (List.pairwise_cons.mp (List.pairwise_cons.mp entry.ownedApart).2).2
    exact (List.pairwise_cons.mp h).1 _ (by simp)
  have nestedRest : (nested initial).Disjoint (temporary initial) ∧ (nested initial).Disjoint (output initial) := by
    have h := (List.pairwise_cons.mp (List.pairwise_cons.mp entry.ownedApart).2).1
    exact ⟨h _ (by simp), h _ (by simp)⟩
  have inCode : ∀ a, MsgFinish.RISCV64.InputCode (finishTarget base) a →
      inRegion (code base) a := by
    intro a inside
    rcases inside with inside | inside | inside
    · exact ⟨finishCode base, c1, inside⟩
    · exact ⟨headerCode base, c2, inside⟩
    · exact ⟨copyCode base, c3, inside⟩
  have live : ∀ t, MsgFinish.RISCV64.Stable p child t → Stable p initial t := by
    intro t h
    exact ⟨frame.stable.1.trans h.1, frame.stable.2.trans h.2⟩
  have readable (a : Address)
      (h : (MsgFinish.RISCV64.input child).Contains a ∨ (MsgFinish.RISCV64.stack child).Contains a) :
      inRegion (inputs p initial ++ [stack initial, nested initial, temporary initial]) a := by
    rcases h with h | h
    · exact ⟨temporary initial, by simp, inFits a h⟩
    · exact ⟨nested initial, by simp, stackFits ▸ h⟩
  refine ⟨(frame.stable.1.registers .cur_privilege rfl).trans entry.platform.user,
    fun t h => entry.platform.profile t (frame.stable.1.trans h),
    ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
    fun a h => entry.platform.execGrant a (inCode a h), fun a h => entry.platform.readGrant a (readable a h),
    ?_, ?_, ?_, fun a h => entry.platform.codeOrdinary a (inCode a h), ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro t h addr width ready span
    apply entry.platform.fetchRam t (live t h) addr width ready
    rcases span with span | span | span
    · exact ⟨finishCode base, c1, span⟩
    · exact ⟨headerCode base, c2, span⟩
    · exact ⟨copyCode base, c3, span⟩
  · intro t h addr own
    exact entry.platform.readRam t (live t h) addr 1 (.inl rfl)
      ⟨temporary initial, by simp, fun i hi => by
        have zero : i = 0 := by omega
        subst i
        simpa only [show BitVec.ofNat 64 0 = 0#64 by rfl, BitVec.add_zero] using inFits addr own⟩ (Nat.mod_one _)
  · intro t h addr span aligned
    exact entry.platform.readRam t (live t h) addr 8 (.inr (.inr rfl))
      ⟨nested initial, by simp, stackFits ▸ span⟩ aligned
  · intro t h addr span aligned
    exact entry.platform.wordWriteRam t (live t h) addr ⟨nested initial, by simp, stackFits ▸ span⟩ aligned
  · exact fun t h a inside => entry.platform.byteWriteRam t (live t h) a (.inr (outFits a inside))
  · intro t h addr span aligned
    exact entry.platform.wordWriteRam t (live t h) addr ⟨output initial, by simp, fun i hi => outFits _ (span i hi)⟩ aligned
  · intro addr span aligned
    exact entry.platform.contiguous addr 8 (.inr rfl)
      ⟨output initial, List.mem_append_right _ out, fun i hi => outFits _ (span i hi)⟩ aligned
  · exact fun t h a inside => entry.platform.readAddress t (live t h) a (readable a inside)
  · exact fun t h => entry.platform.dataProfile t (live t h)
  · exact fun a inside => entry.platform.writeGrant a ⟨nested initial, nest, stackFits ▸ inside⟩
  · exact fun a inside => entry.platform.writeGrant a ⟨output initial, out, outFits a inside⟩
  · exact fun a inside => entry.platform.ownedOrdinary a ⟨temporary initial, temp, inFits a inside⟩
  · exact fun a inside => entry.platform.ownedOrdinary a ⟨output initial, out, outFits a inside⟩
  · exact fun a inside => entry.platform.ownedOrdinary a ⟨nested initial, nest, stackFits ▸ inside⟩
  · intro addr span aligned
    exact entry.platform.contiguous addr 8 (.inr rfl)
      ⟨nested initial, List.mem_append_right _ nest, stackFits ▸ span⟩ aligned
  · intro a b side inside
    have hit : (nested initial).Contains b := stackFits ▸ inside
    rcases side with codeHit | inHit | outHit
    · obtain ⟨r, member, covers⟩ := inCode a codeHit
      exact entry.platform.fixedBacking a b ⟨r, List.mem_append_left _ member, covers⟩ ⟨nested initial, nest, hit⟩
    · exact Ne.symm (distinct_loans entry nest temp nestedRest.1 hit (inFits a inHit))
    · exact Ne.symm (distinct_loans entry nest out nestedRest.2 hit (outFits a outHit))
  · exact fun a b ha hb eq => entry.platform.ownedDistinct a b ⟨nested initial, nest, stackFits ▸ ha⟩
      ⟨nested initial, nest, stackFits ▸ hb⟩ eq
  · intro a b side inside
    rcases side with codeHit | inputHit
    · obtain ⟨r, member, hit⟩ := inCode a codeHit
      exact entry.platform.fixedBacking a b ⟨r, List.mem_append_left _ member, hit⟩
        ⟨output initial, out, outFits b inside⟩
    · exact distinct_loans entry temp out tempOut (inFits a inputHit) (outFits b inside)
  · exact fun a b ha hb eq => entry.platform.ownedDistinct a b
      ⟨output initial, out, outFits a ha⟩ ⟨output initial, out, outFits b hb⟩ eq

end Discv5.RequestMessage.RISCV64
