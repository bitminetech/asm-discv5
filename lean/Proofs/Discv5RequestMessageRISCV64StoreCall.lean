import Proofs.Discv5StoreBERISCV64Presence
import Proofs.Discv5RequestMessageRISCV64Branches
import Proofs.Discv5RequestMessageRISCV64Geometry
import Proofs.Discv5StoreBERISCV64Contract

namespace Discv5.RequestMessage.RISCV64

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM
open Discv5.LogDistance.RISCV64 (Machine)
open Discv5.Bucket.RISCV64 (Placement view)

private theorem store_kept {s t : Machine} (h : StoreBE.RISCV64.Kept s t) : Kept s t := by
  refine ⟨?_, h.tags, h.effects, h.counter, h.choice⟩
  intro r untouched
  exact h.protectedRegisters r (by cases r <;> first | rfl | contradiction)

private theorem store_alignment {p : Placement} {s : Machine} {base : Address}
    (entry : Entry p s base) : (storeTarget base).toNat % 4 = 0 := by
  unfold storeTarget
  rw [BitVec.toNat_sub_of_le (by change 9232 ≤ base.toNat; have := entry.calleesBelow; omega)]
  change (base.toNat - 9232) % 4 = 0
  have := entry.alignment
  have := entry.calleesBelow
  omega

theorem store_entry {p : Placement} {initial s : Machine} {base : Address}
    (entry : Entry p initial base) (frame : Frame p initial s)
    (pc : s.regs.get? .PC = some (storeTarget base))
    (sp : s.regs.get? .x2 = some (stack initial).base)
    (pointer : s.regs.get? .x10 = some (StoreBE.RISCV64.pointer s))
    (value : s.regs.get? .x11 = some (StoreBE.RISCV64.inputValue s))
    (count : s.regs.get? .x12 = some (StoreBE.RISCV64.count s))
    (ra : s.regs.get? .x1 = some (StoreBE.RISCV64.link s))
    (countFit : (StoreBE.RISCV64.output s).size ≤ 8)
    (outValid : (StoreBE.RISCV64.output s).Valid)
    (outTemp : ∀ a, (StoreBE.RISCV64.output s).Contains a → (temporary initial).Contains a)
    (linkAligned : Sail.BitVec.access (StoreBE.RISCV64.link s) 0 = 0#1)
    (linkCaller : (callerCode base).Contains (StoreBE.RISCV64.link s)) :
    StoreBE.RISCV64.Entry (storeLayout p) (storeTarget base) s := by
  have storeMember : storeCode base ∈ code base := by simp [code]
  have temporaryMember : temporary initial ∈ owned initial := by simp [owned]
  have callerMember : callerCode base ∈ code base := by simp [code]
  refine ⟨?_, pc, pointer, value, count, ra, countFit, entry.codeValid _ storeMember,
    outValid, ?_, store_alignment entry, ?_, linkAligned, ?_, ?_, ?_⟩
  · intro i
    have fit := i.isLt
    have hit : (storeCode base).Contains (storeTarget base + BitVec.ofNat 64 i.val) := by
      change (storeTarget base).toNat ≤ _ ∧ _ < (storeTarget base).toNat + 24
      have valid := entry.codeValid _ storeMember
      change (storeTarget base).toNat + 24 ≤ 2^64 at valid
      change i.val < 24 at fit
      rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
      omega
    have same := stable_unchanged entry frame ⟨storeCode base, List.mem_append_left _ storeMember, hit⟩
    exact same.trans (entry.storeLoaded i)
  · intro a codeHit writeHit
    exact entry.stableApart _ (List.mem_append_left _ storeMember) _ temporaryMember a codeHit (outTemp a writeHit)
  · refine ⟨_, sp, ?_⟩
    have eq := stack_nat entry
    have aligned := entry.stackAligned
    rw [eq]
    have lower := entry.stackLower
    omega
  · exact entry.platform.execGrant _ ⟨callerCode base, callerMember, linkCaller⟩
  · have first := (List.pairwise_cons.mp entry.codeApart).1
    exact fun hit => first (storeCode base) (by simp) _ linkCaller hit
  · refine ⟨(frame.stable.1.registers .cur_privilege rfl).trans entry.platform.user,
      ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro t keep
      exact entry.platform.profile t (frame.stable.1.trans (store_kept keep))
    · intro t keep metadata addr width sized span
      have grant := entry.platform.fetchRam t
        ⟨frame.stable.1.trans (store_kept keep), frame.stable.2.trans metadata⟩
        addr width sized ⟨storeCode base, storeMember, span⟩
      rcases sized with rfl | rfl <;> exact grant
    · intro t keep metadata addr inside
      exact entry.platform.byteWriteRam t
        ⟨frame.stable.1.trans (store_kept keep), frame.stable.2.trans metadata⟩
        addr (.inl (outTemp addr inside))
    · exact fun a hit => entry.platform.execGrant a ⟨storeCode base, storeMember, hit⟩
    · exact fun a hit => entry.platform.writeGrant a ⟨temporary initial, temporaryMember, outTemp a hit⟩
    · exact fun a hit => entry.platform.codeOrdinary a ⟨storeCode base, storeMember, hit⟩
    · exact fun a hit => entry.platform.ownedOrdinary a ⟨temporary initial, temporaryMember, outTemp a hit⟩
    · exact fun a b ca ob => entry.platform.fixedBacking a b
        ⟨storeCode base, List.mem_append_left _ storeMember, ca⟩ ⟨temporary initial, temporaryMember, outTemp b ob⟩
    · exact fun a b oa ob => entry.platform.ownedDistinct a b
        ⟨temporary initial, temporaryMember, outTemp a oa⟩ ⟨temporary initial, temporaryMember, outTemp b ob⟩

theorem store_trace_exact {layout : StoreBE.RISCV64.Placement} {s t : Machine} {base : Address}
    {trace : List StoreBE.RISCV64.Access} (entered : StoreBE.RISCV64.Entry layout base s)
    (run : StoreBE.RISCV64.Call base s t trace) :
    trace = StoreBE.RISCV64.publicTrace base (StoreBE.RISCV64.pointer s) (StoreBE.RISCV64.output s).size := by
  obtain ⟨_, retired, _, returned, _⟩ := StoreBE.RISCV64.fetchedCall entered.ram entered.loaded entered.codeAligned
    entered.imageFit entered.outputFit entered.atEntry entered.outputRegister entered.valueRegister
    entered.lengthRegister entered.linkRegister entered.linkAligned entered.length
  refine (StoreBE.RISCV64.retires_first_unique run.retires retired run.returns returned run.first ?_).2
  intro event seen eq
  obtain ⟨i, fit, located⟩ := StoreBE.RISCV64.trace_pcs seen
  apply entered.returnOutside
  rw [← eq, located]
  have h := regionSpan entered.imageFit (offset := i) (width := 1) (by change i + 1 ≤ 24; omega) 0 (by decide)
  simpa only [show BitVec.ofNat 64 0 = 0#64 by rfl, BitVec.add_zero] using h

/-- Consume the checked StoreBE theorem at the actual linked entry. -/
theorem store_checked {p : Placement} {initial s : Machine} {base : Address}
    (checked : Equal StoreBE.RISCV64.requirements)
    (frame : Frame p initial s) (entered : StoreBE.RISCV64.Entry (storeLayout p) (storeTarget base) s)
    (outTemp : ∀ a, (StoreBE.RISCV64.output s).Contains a → (temporary initial).Contains a) :
    ∃ t trace, StoreBE.RISCV64.Call (storeTarget base) s t trace ∧ Frame p initial t ∧
      StoreBE.RISCV64.Kept s t ∧ trace.length = 6 * (StoreBE.RISCV64.output s).size + 3 ∧
      (∀ i : Fin (StoreBE.RISCV64.output s).size,
        (view p t).byteAt (StoreBE.RISCV64.pointer s + BitVec.ofNat 64 i.val) =
          (StoreBE.ethlibEncode (StoreBE.RISCV64.inputValue s) (StoreBE.RISCV64.output s).size)[i.val]'(by simp [i.isLt])) ∧
      (∀ address, ¬(∃ a, (temporary initial).Contains a ∧ address = p.physical a) →
        t.mem.get? address.toNat = s.mem.get? address.toNat) := by
  obtain ⟨⟨t, trace, call, count⟩, _⟩ := checked.termination (storeLayout p) (storeTarget base) s entered
  obtain ⟨kept, _, _⟩ := checked.abi (storeLayout p) (storeTarget base) s t trace entered call
  obtain ⟨_, _, outside, metadata⟩ := checked.memorySafety (storeLayout p) (storeTarget base) s t trace entered call
  have disjoint (address : Address) (excluded : ¬(∃ a, (temporary initial).Contains a ∧ address = p.physical a)) :
      t.mem.get? address.toNat = s.mem.get? address.toNat := by
    apply outside
    rintro ⟨i, fit, atAddr⟩
    have valid := entered.outputFit
    change (StoreBE.RISCV64.pointer s).toNat + (StoreBE.RISCV64.output s).size ≤ 2^64 at valid
    apply excluded
    refine ⟨StoreBE.RISCV64.pointer s + BitVec.ofNat 64 i, outTemp _ ?_, BitVec.eq_of_toNat_eq atAddr⟩
    change (StoreBE.RISCV64.pointer s).toNat ≤ _ ∧
      _ < (StoreBE.RISCV64.pointer s).toNat + (StoreBE.RISCV64.output s).size
    rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
    omega
  have next : Frame p initial t := by
    refine ⟨⟨frame.stable.1.trans (store_kept kept), frame.stable.2.trans metadata⟩, ?_, ?_,
      Discv5.RISCV64.RegistersPresent.trans frame.slots (.store entered call)⟩
    · intro address excluded
      exact (disjoint address (fun ⟨a, hit, same⟩ => excluded ⟨a, ⟨temporary initial, by simp [owned], hit⟩, same⟩)).trans
        (frame.outside address excluded)
    · intro i fits available
      rw [saved_register _ i fits, kept.protectedRegisters, ← saved_register _ i fits]
      · exact frame.present i fits available
      · have cases : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨
            i = 7 ∨ i = 8 ∨ i = 9 ∨ i = 10 ∨ i = 11 ∨ i = 12 := by omega
        rcases cases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl
  exact ⟨t, trace, call, next, kept, count, checked.reference (storeLayout p) (storeTarget base) s t trace entered call, disjoint⟩

end Discv5.RequestMessage.RISCV64
