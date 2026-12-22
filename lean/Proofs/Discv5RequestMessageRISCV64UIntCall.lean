import Proofs.Discv5RequestMessageRISCV64Branches
import Requirements.Discv5RLPUIntRISCV64
import Proofs.Discv5RLPUIntRISCV64Replay

namespace Discv5.RequestMessage.RISCV64

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM
open Discv5.LogDistance.RISCV64 (Machine)
open Discv5.Bucket.RISCV64 (Placement view)

private theorem uint_kept {s t : Machine} (h : RLPUInt.RISCV64.Kept s t) : Kept s t := by
  refine ⟨?_, h.tags, h.effects, h.counter, h.choice⟩
  intro r untouched
  exact h.protectedRegisters r (by cases r <;> first | rfl | contradiction)

private theorem uint_alignment {p : Placement} {s : Machine} {base : Address}
    (entry : Entry p s base) : (uintTarget base).toNat % 4 = 0 := by
  unfold uintTarget
  rw [BitVec.toNat_sub_of_le (by change 9008 ≤ base.toNat; have := entry.calleesBelow; omega)]
  change (base.toNat - 9008) % 4 = 0
  have := entry.alignment
  have := entry.calleesBelow
  omega

theorem uint_entry {p : Placement} {initial s : Machine} {base : Address}
    (entry : Entry p initial base) (frame : Frame p initial s)
    (pc : s.regs.get? .PC = some (uintTarget base))
    (sp : s.regs.get? .x2 = some (stack initial).base)
    (pointer : s.regs.get? .x10 = some (RLPUInt.RISCV64.pointer s))
    (value : s.regs.get? .x11 = some (RLPUInt.RISCV64.inputValue s))
    (ra : s.regs.get? .x1 = some (RLPUInt.RISCV64.link s))
    (outValid : (RLPUInt.RISCV64.output s).base.toNat + (RLPUInt.RISCV64.output s).size < 2^64)
    (outTemp : ∀ a, (RLPUInt.RISCV64.output s).Contains a → (temporary initial).Contains a)
    (linkAligned : (RLPUInt.RISCV64.link s).toNat % 2 = 0)
    (linkCaller : (callerCode base).Contains (RLPUInt.RISCV64.link s)) :
    RLPUInt.RISCV64.Entry (storeLayout p) s (uintTarget base) := by
  have uintMember : uintCode base ∈ code base := by simp [code]
  have temporaryMember : temporary initial ∈ owned initial := by simp [owned]
  have callerMember : callerCode base ∈ code base := by simp [code]
  refine ⟨pc, uint_alignment entry, entry.codeValid _ uintMember, Nat.le_of_lt outValid,
    outValid, ?_, pointer, value, ?_, ra, linkAligned, ?_, ?_, ?_⟩
  · intro i fit
    have hit : (uintCode base).Contains (uintTarget base + BitVec.ofNat 64 i) := by
      change (uintTarget base).toNat ≤ _ ∧ _ < (uintTarget base).toNat + 76
      have valid := entry.codeValid _ uintMember
      change (uintTarget base).toNat + 76 ≤ 2^64 at valid
      change i < 76 at fit
      rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
      omega
    have same := stable_unchanged entry frame ⟨uintCode base, List.mem_append_left _ uintMember, hit⟩
    exact same.trans (entry.uintLoaded i fit)
  · refine ⟨_, sp, ?_⟩
    have eq := stack_nat entry
    have aligned := entry.stackAligned
    rw [eq]
    have lower := entry.stackLower
    omega
  · have first := (List.pairwise_cons.mp entry.codeApart).1
    exact fun hit => first (uintCode base) (by simp) _ linkCaller hit
  · exact entry.platform.execGrant _ ⟨callerCode base, callerMember, linkCaller⟩
  · refine ⟨(frame.stable.1.registers .cur_privilege rfl).trans entry.platform.user,
      ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro t keep
      exact entry.platform.profile t (frame.stable.1.trans (uint_kept keep))
    · intro t keep metadata addr width sized span
      have grant := entry.platform.fetchRam t
        ⟨frame.stable.1.trans (uint_kept keep), frame.stable.2.trans metadata⟩
        addr width sized ⟨uintCode base, uintMember, span⟩
      rcases sized with rfl | rfl <;> exact grant
    · intro t keep metadata addr inside
      exact entry.platform.byteWriteRam t
        ⟨frame.stable.1.trans (uint_kept keep), frame.stable.2.trans metadata⟩
        addr (.inl (outTemp addr inside))
    · exact fun a hit => entry.platform.execGrant a ⟨uintCode base, uintMember, hit⟩
    · exact fun a hit => entry.platform.writeGrant a ⟨temporary initial, temporaryMember, outTemp a hit⟩
    · exact fun a hit => entry.platform.codeOrdinary a ⟨uintCode base, uintMember, hit⟩
    · exact fun a hit => entry.platform.ownedOrdinary a ⟨temporary initial, temporaryMember, outTemp a hit⟩
    · exact fun a b ca ob => entry.platform.fixedBacking a b
        ⟨uintCode base, List.mem_append_left _ uintMember, ca⟩ ⟨temporary initial, temporaryMember, outTemp b ob⟩
    · exact fun a b oa ob => entry.platform.ownedDistinct a b
        ⟨temporary initial, temporaryMember, outTemp a oa⟩ ⟨temporary initial, temporaryMember, outTemp b ob⟩

def uintTrace (base pointer value : Address) : List RLPUInt.RISCV64.Access :=
  let byte := RLPUInt.prefixByte value
  [RLPUInt.RISCV64.event base 0] ++
    if value = 0#64 then [RLPUInt.RISCV64.event base 1, RLPUInt.RISCV64.event base 2 pointer byte, RLPUInt.RISCV64.event base 3, RLPUInt.RISCV64.event base 4]
    else [RLPUInt.RISCV64.event base 5, RLPUInt.RISCV64.event base 6] ++
      if value.toNat < 128 then [RLPUInt.RISCV64.event base 7 pointer byte, RLPUInt.RISCV64.event base 8, RLPUInt.RISCV64.event base 9]
      else [RLPUInt.RISCV64.event base 10, RLPUInt.RISCV64.event base 11] ++ RLPUInt.RISCV64.countTrace base (RLPUInt.lengthBytes value) ++
        [RLPUInt.RISCV64.event base 15, RLPUInt.RISCV64.event base 16 pointer byte, RLPUInt.RISCV64.event base 17, RLPUInt.RISCV64.event base 18] ++
        RLPUInt.RISCV64.writeTrace base value (RLPUInt.lengthBytes value) (pointer + 1#64)

private theorem uint_trace_pc {layout : StoreBE.RISCV64.Placement} {s t : Machine} {base : Address}
    {trace : List RLPUInt.RISCV64.Access} (size : (RLPUInt.RISCV64.textRegion base).Valid)
    (run : RLPUInt.RISCV64.Retires layout base s trace t) :
    ∀ a ∈ trace, (RLPUInt.RISCV64.textRegion base).Contains a.pc := by
  induction run with
  | done => simp
  | next site member _ _ _ _ _ _ _ ih =>
    intro a seen
    rcases List.mem_cons.mp seen with rfl | other
    · obtain ⟨i, fit, eq⟩ := List.mem_iff_getElem.mp member
      have bound : ∀ j : Fin 25, (RLPUInt.RISCV64.siteAt j).offset < 76 := by decide +kernel
      have h : site.offset < 76 := eq ▸ bound ⟨i, fit⟩
      have noWrap : base.toNat + 76 ≤ 2^64 := size
      change base.toNat ≤ (base + BitVec.ofNat 64 site.offset).toNat ∧
        (base + BitVec.ofNat 64 site.offset).toNat < base.toNat + 76
      rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
      omega
    · exact ih a other

theorem uint_trace_exact {layout : StoreBE.RISCV64.Placement} {s t : Machine} {base : Address}
    {trace : List RLPUInt.RISCV64.Access} (checked : Equal RLPUInt.RISCV64.requirements)
    (entry : RLPUInt.RISCV64.Entry layout s base) (run : RLPUInt.RISCV64.Completed layout base s t trace) :
    trace = uintTrace base (RLPUInt.RISCV64.pointer s) (RLPUInt.RISCV64.inputValue s) := by
  obtain ⟨_, _, _, _, unique⟩ := checked.termination layout s base entry
  obtain ⟨canonical, native, returned, _⟩ := RLPUInt.RISCV64.replay entry
  have finished : RLPUInt.RISCV64.Completed layout base s canonical (RLPUInt.RISCV64.callTrace s base) := by
    refine ⟨native, returned, fun e seen equal => entry.linkOutside ?_⟩
    exact equal ▸ uint_trace_pc entry.codeExtent native e seen
  exact (unique t trace run).2.trans (unique canonical _ finished).2.symm

/-- Consume the checked scalar RLP theorem at either of the caller's linked sites. -/
theorem uint_checked {p : Placement} {initial s : Machine} {base : Address}
    (checked : Equal RLPUInt.RISCV64.requirements)
    (frame : Frame p initial s) (entered : RLPUInt.RISCV64.Entry (storeLayout p) s (uintTarget base))
    (outTemp : ∀ a, (RLPUInt.RISCV64.output s).Contains a → (temporary initial).Contains a) :
    ∃ t trace, RLPUInt.RISCV64.Completed (storeLayout p) (uintTarget base) s t trace ∧
      Frame p initial t ∧ RLPUInt.RISCV64.Kept s t ∧ trace.length ≤ 74 ∧
      t.mem = (StoreBE.RISCV64.outputMemory (storeLayout p) s
        (RLPUInt.RISCV64.pointer s) (RLPUInt.ethlibReference (RLPUInt.RISCV64.inputValue s))).mem ∧
      t.regs.get? .x10 = some (RLPUInt.RISCV64.pointer s +
        BitVec.ofNat 64 (RLPUInt.ethlibReference (RLPUInt.RISCV64.inputValue s)).length) ∧
      (∀ address, ¬(∃ a, (RLPUInt.RISCV64.output s).Contains a ∧ address = p.physical a) →
        t.mem.get? address.toNat = s.mem.get? address.toNat) := by
  obtain ⟨t, trace, call, count, unique⟩ := checked.termination (storeLayout p) s (uintTarget base) entered
  obtain ⟨_, _, _, kept⟩ := checked.abi (storeLayout p) s (uintTarget base) t trace entered call
  obtain ⟨_, outside, metadata⟩ := checked.memorySafety (storeLayout p) s (uintTarget base) t trace entered call
  have disjoint (address : Address) (excluded : ¬(∃ a, (RLPUInt.RISCV64.output s).Contains a ∧ address = p.physical a)) :
      t.mem.get? address.toNat = s.mem.get? address.toNat := by
    apply outside
    rintro ⟨i, fit, atAddr⟩
    have valid := entered.outputExtent
    change (RLPUInt.RISCV64.pointer s).toNat + (RLPUInt.RISCV64.output s).size ≤ 2^64 at valid
    apply excluded
    refine ⟨RLPUInt.RISCV64.pointer s + BitVec.ofNat 64 i, ?_, BitVec.eq_of_toNat_eq atAddr⟩
    change (RLPUInt.RISCV64.pointer s).toNat ≤ _ ∧
      _ < (RLPUInt.RISCV64.pointer s).toNat + (RLPUInt.RISCV64.output s).size
    rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
    omega
  obtain ⟨last, path, returnedSlot, _⟩ := RLPUInt.RISCV64.Scheduled.uniform_replay entered
  have same : last = t := (unique _ _ ⟨path.serial, returnedSlot, fun ev seen eq =>
    entered.linkOutside (eq ▸ uint_trace_pc entered.codeExtent path.serial ev seen)⟩).1
  have slots := same ▸ path.slots
  have next : Frame p initial t := by
    refine ⟨⟨frame.stable.1.trans (uint_kept kept), frame.stable.2.trans metadata⟩, ?_, ?_,
      Discv5.RISCV64.RegistersPresent.trans frame.slots slots⟩
    · intro address excluded
      exact (disjoint address (fun ⟨a, hit, same⟩ => excluded ⟨a, ⟨temporary initial, by simp [owned], outTemp a hit⟩, same⟩)).trans
        (frame.outside address excluded)
    · intro i fits available
      rw [saved_register _ i fits, kept.protectedRegisters, ← saved_register _ i fits]
      · exact frame.present i fits available
      · have cases : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨
            i = 7 ∨ i = 8 ∨ i = 9 ∨ i = 10 ∨ i = 11 ∨ i = 12 := by omega
        rcases cases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl
  obtain ⟨memory, pointer⟩ := checked.reference (storeLayout p) s (uintTarget base) t trace entered call
  exact ⟨t, trace, call, next, kept, count, memory, pointer, disjoint⟩

end Discv5.RequestMessage.RISCV64
