import Proofs.Discv5ShellReceiveMacOSX86ClockGrant

namespace Discv5.ShellReceive.MacOS.X86_64

open X86
open Discv5.Bucket.X86_64 (spillAddress spillRegister continuation)
open Discv5.ShellReceive.X86_64.Linux (popInstruction popState)
open Discv5.Action.X86_64 (Access)

set_option maxRecDepth 5000
set_option maxHeartbeats 2000000

namespace Clock
open Discv5.ShellNow.X86_64.MacOS
open Discv5.Baseline (Region)
open Discv5.Bucket.X86_64 (read_word_unchanged)

theorem in_region (r : Region) (ok : r.Valid) (i : Nat) (small : i < r.size) :
    r.Contains (r.base + BitVec.ofNat 64 i) := by
  unfold Region.Valid at ok
  unfold Region.Contains
  rw [BitVec.toNat_add, BitVec.toNat_ofNat]
  omega

theorem clock_entry {s : Cpu} {exports : String → Val} {api : Val} {g : Rights}
    (e : EntryLoans s exports) (h : Mapping s api g) : Enabled g api (clockChild s) := by
  have basePC : (prologue s).rip = pcAt s.rip LocalCall.now.slot := rfl
  obtain ⟨pc,_,link,live,_⟩ := local_call .now s.rip (prologue s) basePC e.live e.target
  have rsp := (clock_link e).2.1
  change (clockChild s).rip = clockBase s at pc
  change Discv5.ShellNow.X86_64.MacOS.continuation (clockChild s) = clockLink s at link
  let sp := (clockChild s).regs.rsp
  have lower := h.lower
  have align := h.aligned
  have limit := s.regs.rsp.isLt
  have stack : sp.toNat = s.regs.rsp.toNat - 272 := by
    unfold sp
    rw [rsp]
    exact frame_address lower (n := 272) (by decide)
  have size : (frame sp).base.toNat = s.regs.rsp.toNat - 288 := by
    change (sp - 16#64).toNat = _
    rw [BitVec.toNat_sub]
    change (2^64 - 16 + sp.toNat) % 2^64 = _
    omega
  have inFrame (a : Val) (inside : (frame sp).Contains a) :
      belowEntry s a ∧ ¬(returnSlot sp).Contains a := by
    change (frame sp).base.toNat ≤ a.toNat ∧ a.toNat < (frame sp).base.toNat + 16 at inside
    change belowEntry s a ∧ ¬ (sp.toNat ≤ a.toNat ∧ a.toNat < sp.toNat + 8)
    unfold belowEntry
    omega
  refine ⟨?_,live,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,h.native,?_,?_,?_,?_⟩
  · intro i hi
    rw [pc]
    refine (preserved e lower _ ?_).trans (h.loaded i hi)
    exact fun overlap => (h.frame _ overlap).2.2.2.1 (in_region _ h.code i hi)
  · change sp.toNat % 16 = 8
    omega
  · change 16 ≤ sp.toNat
    omega
  · rw [pc]; exact h.code
  · rw [pc]; exact h.slot
  · change (frame sp).base.toNat + 16 ≤ 2^64
    omega
  · change sp.toNat + 8 ≤ 2^64
    omega
  · rw [pc,← h.eager]
    apply read_word_unchanged
    intro i hi
    exact preserved e lower _ fun overlap => (h.frame _ overlap).2.2.2.2 (in_region _ h.slot i hi)
  · rw [pc]
    intro a inside
    obtain ⟨below,away⟩ := inFrame a inside
    exact ⟨(h.frame a below).2.2.2.1,(h.frame a below).2.2.2.2,away⟩
  · rw [pc]; exact h.execute
  · rw [pc]
    intro a whereAt
    have readBelow (b : belowEntry s a) := And.intro (h.frame a b).1 (h.frame a b).2.2.1
    rcases whereAt with inside | inside | slot
    · exact readBelow (inFrame a inside).1
    · apply readBelow
      change sp.toNat ≤ a.toNat ∧ a.toNat < sp.toNat + 8 at inside
      unfold belowEntry
      omega
    · exact h.read _ slot
  · intro a inside
    have b := h.frame a (inFrame a inside).1
    exact ⟨b.2.1,b.2.2.1⟩
  · have inside : belowEntry s (sp + 8) := by
      unfold belowEntry
      rw [BitVec.toNat_add]
      change s.regs.rsp.toNat ≤ (sp.toNat + 8) % 2^64 + 288 ∧ (sp.toNat + 8) % 2^64 < _
      omega
    exact (h.frame _ inside).2.2.1
  · rw [link]; exact h.link
  · rw [pc,link]; exact h.separate
  · rw [pc,link]; exact h.outside

end Clock

end Discv5.ShellReceive.MacOS.X86_64
