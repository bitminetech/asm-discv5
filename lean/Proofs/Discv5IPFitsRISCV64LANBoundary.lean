import Proofs.Discv5IPFitsRISCV64PrefixBoundary
import Equal.Discv5IPLANRISCV64

set_option maxRecDepth 4096
set_option maxHeartbeats 1800000

namespace Discv5.IPFits.RISCV64

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM
open Discv5.LogDistance.RISCV64 (Machine)
open Discv5.Bucket.RISCV64 (Placement view)

def lanPlacement (p : Placement) (s : Machine) : Discv5.IPLAN.RISCV64.Placement :=
  ⟨view p s, p.physical, p.ordinary⟩

theorem lan_stable {p : Placement} {initial u t : Machine} {base endpoint : Address}
    (frame : Frame p initial u)
    (kept : Discv5.IPLAN.RISCV64.Stable (lanPlacement p u) base endpoint u t) :
    Stable p initial t := by
  have regs : Kept u t := by
    refine ⟨?_, kept.1.tags, kept.1.output, kept.1.counter, kept.1.choice⟩
    intro r protectedRegister
    apply kept.1.registers
    cases r <;> simp_all [Discv5.IPLAN.RISCV64.writable, volatile]
  exact ⟨frame.stable.1.trans regs, frame.stable.2.trans kept.2.1⟩

theorem lan_mapping_same {p : Placement} {u t : Machine} {base endpoint addr : Address}
    (kept : Discv5.IPLAN.RISCV64.Stable (lanPlacement p u) base endpoint u t)
    (owned : Discv5.IPLAN.RISCV64.leased endpoint base addr) :
    (view p t).byteAt addr = (view p u).byteAt addr := by
  have same := kept.2.2 addr owned
  change t.mem[(p.physical addr).toNat]? = u.mem[(p.physical addr).toNat]? at same
  change (t.mem[(p.physical addr).toNat]?).getD 0 = (u.mem[(p.physical addr).toNat]?).getD 0
  rw [same]

theorem lan_boundary {p : Placement} {initial u : Machine} {base endpoint : Address}
    (entry : Entry p initial base) (frame : Frame p initial u)
    (loan : ∀ addr, (Discv5.IPLAN.RISCV64.input endpoint).Contains addr → InputData p initial addr) :
    Discv5.IPLAN.RISCV64.LinuxBoundary (lanPlacement p u) (lanTarget base) endpoint u := by
  constructor
  · exact (frame.stable.1.registers .cur_privilege rfl).trans entry.platform.user
  · intro t kept
    exact entry.platform.profile t (lan_stable frame kept)
  · intro t kept addr width hw span
    have grant := entry.platform.fetchRam t (lan_stable frame kept) addr width hw (.inr (.inl span))
    have same : mappedBytes (view p t) addr width = mappedBytes (view p u) addr width := by
      apply mapped_congr
      intro i hi
      exact lan_mapping_same kept (.inl (span i hi))
    change ReadAt (view p u) t addr (p.physical addr) width (.InstructionFetch ())
    unfold ReadAt at grant ⊢
    rw [← same]
    exact grant
  · intro t kept addr width hw aligned span
    have naturallyAligned : addr.toNat % width = 0 := by
      rcases hw with h | h
      · simpa only [h] using Nat.mod_one addr.toNat
      · simpa only [h] using aligned h
    have grant := entry.platform.inputRam t (lan_stable frame kept) addr width hw naturallyAligned
      (fun i hi => loan _ (span i hi))
    have same : mappedBytes (view p t) addr width = mappedBytes (view p u) addr width := by
      apply mapped_congr
      intro i hi
      exact lan_mapping_same kept (.inr (span i hi))
    change ReadAt (view p u) t addr (p.physical addr) width (.Load .Data)
    unfold ReadAt at grant ⊢
    rw [← same]
    exact grant
  · intro t kept addr inside
    exact entry.platform.readAddress t (lan_stable frame kept) addr (.inl (loan addr inside))
  · intro t kept
    exact entry.platform.dataProfile t (lan_stable frame kept)
  · intro addr inside
    exact entry.platform.execGrant addr (.inr (.inl inside))
  · intro addr inside
    exact entry.platform.readGrant addr (.inl (loan addr inside))


theorem lan_image {p : Placement} {initial u : Machine} {base : Address}
    (entry : Entry p initial base) (frame : Frame p initial u) :
    ∀ i < Discv5.IPLAN.RISCV64.imageBytes.length,
      (view p u).byteAt (lanTarget base + BitVec.ofNat 64 i) = Discv5.IPLAN.RISCV64.imageBytes[i]! := by
  intro i hi
  have bound : i < Discv5.IPLAN.Image.riscv64.length := by
    simpa [Discv5.IPLAN.RISCV64.imageBytes] using hi
  have span := address_span entry.lanValid (off := i) (width := 1) (by
    change i + 1 ≤ 172
    have h : Discv5.IPLAN.Image.riscv64.length = 172 := by decide
    omega)
  have own := span 0 (by decide)
  have same := code_unchanged entry frame (.inr (.inl (by simpa [lanCode] using own)))
  have loaded := entry.lanLoaded i bound
  have eq : Discv5.IPLAN.RISCV64.imageBytes[i]! = Discv5.IPLAN.Image.riscv64[i]!.toBitVec := by
    rw [getElem!_pos Discv5.IPLAN.RISCV64.imageBytes i hi,
      getElem!_pos Discv5.IPLAN.Image.riscv64 i bound]
    exact List.getElem_map UInt8.toBitVec
  simpa only [eq] using same.trans loaded

theorem lan_alignment {p : Placement} {initial : Machine} {base : Address}
    (entry : Entry p initial base) : (lanTarget base).toNat % 4 = 0 := by
  unfold lanTarget
  rw [BitVec.toNat_sub_of_le entry.codeBelow]
  change (base.toNat - 240) % 4 = 0
  have h := entry.alignment
  have low := entry.codeBelow
  omega

theorem lan_child_entry {p : Placement} {initial u : Machine} {base endpoint ret : Address}
    (entry : Entry p initial base) (frame : Frame p initial u)
    (pc : u.regs.get? .PC = some (lanTarget base))
    (pointer : u.regs.get? .x10 = some endpoint)
    (link : u.regs.get? .x1 = some ret)
    (sp : u.regs.get? .x2 = some (stack initial).base)
    (loan : ∀ addr, (Discv5.IPLAN.RISCV64.input endpoint).Contains addr → InputData p initial addr)
    (valid : (⟨endpoint, 32⟩ : Region).Valid) (aligned : endpoint.toNat % 8 = 0)
    (family : Discv5.IPLAN.RISCV64.family (view p u) endpoint = 4#64 ∨
      Discv5.IPLAN.RISCV64.family (view p u) endpoint = 6#64)
    (retAligned : Sail.BitVec.access ret 0 = 0#1)
    (retOutside : ¬(lanCode base).Contains ret) (retExec : p.executable ret) :
    Discv5.IPLAN.RISCV64.Entry (lanPlacement p u) u := by
  have knownPC : Discv5.IPLAN.RISCV64.pc u = lanTarget base := by simp [Discv5.IPLAN.RISCV64.pc, pc]
  have knownEndpoint : Discv5.IPLAN.RISCV64.endpoint u = endpoint := by simp [Discv5.IPLAN.RISCV64.endpoint, pointer]
  have knownLink : Discv5.IPLAN.RISCV64.link u = ret := by simp [Discv5.IPLAN.RISCV64.link, link]
  constructor
  · simpa only [knownPC, knownEndpoint] using lan_boundary entry frame loan
  · simpa only [knownPC, lanPlacement] using lan_image entry frame
  · simpa only [knownPC, Discv5.IPLAN.RISCV64.code, lanCode] using entry.lanValid
  · simpa only [knownPC] using lan_alignment entry
  · simpa only [knownEndpoint] using valid
  · simpa only [knownEndpoint] using aligned
  · exact ⟨_, sp, prefix_call_stack_aligned entry⟩
  · simpa only [knownPC] using pc
  · simpa only [knownEndpoint] using pointer
  · simpa only [knownLink] using link
  · simpa only [knownEndpoint, lanPlacement] using family
  · simpa only [knownLink] using retAligned
  · simpa only [knownLink, knownPC, Discv5.IPLAN.RISCV64.code, lanCode] using retOutside
  · simpa only [knownLink, lanPlacement, view] using retExec


theorem lan_return_grants {p : Placement} {initial : Machine} {base : Address}
    (entry : Entry p initial base) (j : Index) :
    Sail.BitVec.access (sitePC base j) 0 = 0#1 ∧
      ¬(lanCode base).Contains (sitePC base j) ∧ p.executable (sitePC base j) := by
  have shape := geometry (site_mem j)
  have span := body_span entry.callerValid (off := (siteAt j).offset) (width := 1) (by omega)
  have own : (callerCode base).Contains (sitePC base j) := by simpa [sitePC] using span 0 (by decide)
  refine ⟨site_even entry j, ?_, entry.platform.execGrant _ (.inl own)⟩
  intro inside
  have low := entry.codeBelow
  have nat : (lanTarget base).toNat = base.toNat - 240 := BitVec.toNat_sub_of_le low
  change (lanTarget base).toNat ≤ (sitePC base j).toNat ∧
    (sitePC base j).toNat < (lanTarget base).toNat + 172 at inside
  change base.toNat ≤ (sitePC base j).toNat ∧ (sitePC base j).toNat < base.toNat + 320 at own
  omega

theorem lan_family_unchanged {p : Placement} {initial u : Machine} {base endpoint : Address}
    (entry : Entry p initial base) (frame : Frame p initial u)
    (span : ∀ i < 8, InputData p initial (endpoint + 8#64 + BitVec.ofNat 64 i)) :
    Discv5.IPLAN.RISCV64.family (view p u) endpoint = Discv5.IPLAN.RISCV64.family (view p initial) endpoint := by
  unfold Discv5.IPLAN.RISCV64.family
  apply mapped_congr
  intro i hi
  exact input_unchanged entry frame (span i hi)


theorem candidate_lan_entry {p : Placement} {initial s : Machine} {base : Address}
    (entry : Entry p initial base) (cursor : Cursor p initial base 35 s)
    (candidate : s.regs.get? .x10 = some (candidateBase initial)) :
    Discv5.IPLAN.RISCV64.Entry (lanPlacement p (enterLAN s base)) (enterLAN s base) := by
  let u := enterLAN s base
  have call := invoke_candidate_lan entry cursor
  have hp : u.regs.get? .x10 = some (candidateBase initial) :=
    written_read _ _ (by decide) (by decide) (by decide) candidate
  have loan : ∀ addr, (Discv5.IPLAN.RISCV64.input (candidateBase initial)).Contains addr → InputData p initial addr := by
    intro addr inside
    exact .inr (.inl (by simpa [Discv5.IPLAN.RISCV64.input, candidateLoan] using inside))
  have span : ∀ i < 8, InputData p initial (candidateBase initial + 8#64 + BitVec.ofNat 64 i) := by
    intro i hi
    exact .inr (.inl (candidate_family_span entry i hi))
  have same := lan_family_unchanged entry call.2.1 span
  have family : Discv5.IPLAN.RISCV64.family (view p u) (candidateBase initial) = 4#64 ∨
      Discv5.IPLAN.RISCV64.family (view p u) (candidateBase initial) = 6#64 := by
    rw [same]
    exact entry.candidateFamily
  have valid : (⟨candidateBase initial, 32⟩ : Region).Valid := entry.candidateValid
  have ret := lan_return_grants entry 36
  exact lan_child_entry entry call.2.1 call.2.2.1 hp call.2.2.2.1 call.2.2.2.2.1
    loan valid entry.candidateAligned family ret.1 ret.2.1 ret.2.2

theorem candidate_lan_completed {p : Placement} {initial s : Machine} {base : Address}
    (entry : Entry p initial base) (cursor : Cursor p initial base 35 s)
    (candidate : s.regs.get? .x10 = some (candidateBase initial)) :
    ∃ final trace, Discv5.IPLAN.RISCV64.Completed (enterLAN s base) final trace ∧
      Discv5.IPLAN.RISCV64.Kept (enterLAN s base) final ∧ final.mem = (enterLAN s base).mem ∧
      final.regs.get? .PC = some (sitePC base 36) ∧
      final.regs.get? .x10 = some (Discv5.IPLAN.reference
        (Discv5.IPLAN.RISCV64.family (view p (enterLAN s base)) (candidateBase initial))
        (Discv5.IPLAN.RISCV64.address (view p (enterLAN s base)) (candidateBase initial))) := by
  let u := enterLAN s base
  let place := lanPlacement p u
  have child := candidate_lan_entry entry cursor candidate
  obtain ⟨final, trace, run, bounded, unique, partialRun⟩ := RISCV64.discv5_ip_lan.equal.termination place u child
  have abi := RISCV64.discv5_ip_lan.equal.abi place u final trace child run
  have mem := RISCV64.discv5_ip_lan.equal.memorySafety place u final trace child run
  have result := RISCV64.discv5_ip_lan.equal.reference place u final trace child run
  have call := invoke_candidate_lan entry cursor
  have link : u.regs.get? .x1 = some (sitePC base 36) := call.2.2.2.1
  have ptr : u.regs.get? .x10 = some (candidateBase initial) :=
    written_read _ _ (by decide) (by decide) (by decide) candidate
  refine ⟨final, trace, run, abi.1, mem.2, ?_, ?_⟩
  · simpa [Discv5.IPLAN.RISCV64.link, link] using abi.2
  · simpa [lanPlacement, Discv5.IPLAN.RISCV64.endpoint, ptr] using result


theorem lan_target_inside {p : Placement} {initial : Machine} {base : Address}
    (entry : Entry p initial base) : lanTarget base ≠ returnPC initial := by
  intro same
  have own := address_span entry.lanValid (off := 0) (width := 1) (by change 0 + 1 ≤ 172; decide) 0 (by decide)
  have code : InputCode base (lanTarget base) := .inr (.inl (by simpa [lanCode] using own))
  exact entry.linkApart.1 (same ▸ code)

theorem candidate_lan_run {p : Placement} {initial s : Machine} {base : Address}
    (entry : Entry p initial base) (cursor : Cursor p initial base 35 s)
    (candidate : s.regs.get? .x10 = some (candidateBase initial)) :
    ∃ final trace, Replay base (returnPC initial) s trace final ∧ Cursor p initial base 36 final ∧
      final.regs.get? .x10 = some (Discv5.IPLAN.reference
        (Discv5.IPLAN.RISCV64.family (view p (enterLAN s base)) (candidateBase initial))
        (Discv5.IPLAN.RISCV64.address (view p (enterLAN s base)) (candidateBase initial))) ∧
      ∀ r, Discv5.IPLAN.RISCV64.writable r = false → r ≠ .x1 → final.regs.get? r = s.regs.get? r := by
  let u := enterLAN s base
  have call := invoke_candidate_lan entry cursor
  obtain ⟨final, childTrace, run, kept, memory, returned, result⟩ := candidate_lan_completed entry cursor candidate
  have resume : ∃ site ∈ sites, final.regs.get? .PC = some (base + BitVec.ofNat 64 site.offset) := by
    exact ⟨siteAt 36, site_mem 36, returned⟩
  have replay : Replay base (returnPC initial) u (childTrace.map Event.lan) final := by
    simpa using (Replay.lan call.2.2.1 (lan_target_inside entry) run resume (Replay.done final))
  have frame : Frame p initial final := call.2.1.lanFrame kept memory
  have sp : final.regs.get? .x2 = some (stack initial).base :=
    (kept.registers .x2 rfl).trans call.2.2.2.2.1
  have spills : SpillsIntact p initial final := by
    intro j hj k hk
    rw [memory]
    exact call.2.2.2.2.2 j hj k hk
  refine ⟨final, _, call.1.toReplay.append replay, ⟨returned, frame, sp, spills⟩, result, ?_⟩
  intro r untouched notLink
  have notPC : r ≠ .PC := by intro eq; subst r; cases untouched
  have notNext : r ≠ .nextPC := by intro eq; subst r; cases untouched
  rw [kept.registers r untouched]
  unfold enterLAN advanceData
  repeat first | rw [read_put_other _ _ _ _ notPC] | rw [read_put_other _ _ _ _ notNext] |
    rw [read_put_other _ _ _ _ notLink]


theorem slot_lan_geometry {p : Placement} {initial : Machine} {base : Address}
    (entry : Entry p initial base) (i : Nat) (within : i < slots) :
    (⟨slotBase p initial i + 72#64, 32⟩ : Region).Valid ∧
      (slotBase p initial i + 72#64).toNat % 8 = 0 ∧
      ∀ addr, (Discv5.IPLAN.RISCV64.input (slotBase p initial i + 72#64)).Contains addr → InputData p initial addr := by
  have valid := entry.tableValid
  have aligned := entry.stateAligned
  unfold slots at within
  unfold slots stride at valid
  have tableNat : (tableBase p initial).toNat = (stateBase p initial).toNat + 0x830 := by
    unfold tableBase
    rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by decide : 0x830 < 2^64),
      Nat.mod_eq_of_lt (by omega)]
  have inner : (slotBase p initial i).toNat = (stateBase p initial).toNat + 0x830 + i * 448 := by
    unfold slotBase stride
    rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : i * 448 < 2^64),
      tableNat, Nat.mod_eq_of_lt (by omega)]
  have addr72 : (slotBase p initial i + 72#64).toNat = (stateBase p initial).toNat + 0x830 + i * 448 + 72 := by
    rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by decide : 72 < 2^64), inner,
      Nat.mod_eq_of_lt (by omega)]
  have addr80 : (slotBase p initial i + 72#64 + 8#64).toNat = (stateBase p initial).toNat + 0x830 + i * 448 + 80 := by
    rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by decide : 8 < 2^64), addr72,
      Nat.mod_eq_of_lt (by omega)]
  refine ⟨?_, ?_, ?_⟩
  · change (slotBase p initial i + 72#64).toNat + 32 ≤ 2^64
    omega
  · rw [addr72]
    omega
  · intro addr inside
    apply Or.inr; apply Or.inr; apply Or.inr
    change (tableBase p initial).toNat ≤ addr.toNat ∧ addr.toNat < (tableBase p initial).toNat + slots * stride
    change (slotBase p initial i + 72#64 + 8#64).toNat ≤ addr.toNat ∧
      addr.toNat < (slotBase p initial i + 72#64 + 8#64).toNat + 24 at inside
    rw [tableNat, addr80] at *
    unfold slots stride
    omega

theorem slot_lan_entry {p : Placement} {initial s : Machine} {base : Address}
    (entry : Entry p initial base) (cursor : Cursor p initial base 71 s)
    (i : Nat) (within : i < slots)
    (pointer : s.regs.get? .x10 = some (slotBase p initial i + 72#64))
    (familySame : mappedBytes (view p initial) (slotBase p initial i + 80#64) 8 =
      mappedBytes (view p initial) (candidateBase initial + 8#64) 8) :
    Discv5.IPLAN.RISCV64.Entry (lanPlacement p (enterSlotLAN s base)) (enterSlotLAN s base) := by
  let u := enterSlotLAN s base
  have call := invoke_slot_lan entry cursor
  have hp : u.regs.get? .x10 = some (slotBase p initial i + 72#64) :=
    written_read _ _ (by decide) (by decide) (by decide) pointer
  obtain ⟨valid, aligned, loan⟩ := slot_lan_geometry entry i within
  have span : ∀ j < 8, InputData p initial (slotBase p initial i + 72#64 + 8#64 + BitVec.ofNat 64 j) := by
    intro j hj
    simpa only [BitVec.add_assoc, show (72#64 + 8#64) = 80#64 from rfl] using slot_input entry i 80 8 within (by decide) j hj
  have unchanged := lan_family_unchanged entry call.2.1 span
  have family : Discv5.IPLAN.RISCV64.family (view p u) (slotBase p initial i + 72#64) = 4#64 ∨
      Discv5.IPLAN.RISCV64.family (view p u) (slotBase p initial i + 72#64) = 6#64 := by
    rw [unchanged]
    have cand : mappedBytes (view p initial) (candidateBase initial + 8#64) 8 = 4#64 ∨
        mappedBytes (view p initial) (candidateBase initial + 8#64) 8 = 6#64 := by
      exact entry.candidateFamily
    change mappedBytes (view p initial) (slotBase p initial i + 72#64 + 8#64) 8 = 4#64 ∨
      mappedBytes (view p initial) (slotBase p initial i + 72#64 + 8#64) 8 = 6#64
    rw [show slotBase p initial i + 72#64 + 8#64 = slotBase p initial i + 80#64 by simp [BitVec.add_assoc], familySame]
    exact cand
  have ret := lan_return_grants entry 72
  exact lan_child_entry entry call.2.1 call.2.2.1 hp call.2.2.2.1 call.2.2.2.2.1
    loan valid aligned family ret.1 ret.2.1 ret.2.2


theorem slot_lan_completed {p : Placement} {initial s : Machine} {base : Address}
    (entry : Entry p initial base) (cursor : Cursor p initial base 71 s)
    (i : Nat) (within : i < slots)
    (pointer : s.regs.get? .x10 = some (slotBase p initial i + 72#64))
    (familySame : mappedBytes (view p initial) (slotBase p initial i + 80#64) 8 =
      mappedBytes (view p initial) (candidateBase initial + 8#64) 8) :
    ∃ final trace, Discv5.IPLAN.RISCV64.Completed (enterSlotLAN s base) final trace ∧
      Discv5.IPLAN.RISCV64.Kept (enterSlotLAN s base) final ∧ final.mem = (enterSlotLAN s base).mem ∧
      final.regs.get? .PC = some (sitePC base 72) ∧
      final.regs.get? .x10 = some (Discv5.IPLAN.reference
        (Discv5.IPLAN.RISCV64.family (view p (enterSlotLAN s base)) (slotBase p initial i + 72#64))
        (Discv5.IPLAN.RISCV64.address (view p (enterSlotLAN s base)) (slotBase p initial i + 72#64))) := by
  let u := enterSlotLAN s base
  let place := lanPlacement p u
  have child := slot_lan_entry entry cursor i within pointer familySame
  obtain ⟨final, trace, run, bounded, unique, partialRun⟩ := RISCV64.discv5_ip_lan.equal.termination place u child
  have abi := RISCV64.discv5_ip_lan.equal.abi place u final trace child run
  have mem := RISCV64.discv5_ip_lan.equal.memorySafety place u final trace child run
  have result := RISCV64.discv5_ip_lan.equal.reference place u final trace child run
  have call := invoke_slot_lan entry cursor
  have link : u.regs.get? .x1 = some (sitePC base 72) := call.2.2.2.1
  have ptr : u.regs.get? .x10 = some (slotBase p initial i + 72#64) :=
    written_read _ _ (by decide) (by decide) (by decide) pointer
  refine ⟨final, trace, run, abi.1, mem.2, ?_, ?_⟩
  · simpa [Discv5.IPLAN.RISCV64.link, link] using abi.2
  · simpa [lanPlacement, Discv5.IPLAN.RISCV64.endpoint, ptr] using result



theorem slot_lan_run {p : Placement} {initial s : Machine} {base : Address}
    (entry : Entry p initial base) (cursor : Cursor p initial base 71 s)
    (i : Nat) (within : i < slots)
    (pointer : s.regs.get? .x10 = some (slotBase p initial i + 72#64))
    (familySame : mappedBytes (view p initial) (slotBase p initial i + 80#64) 8 =
      mappedBytes (view p initial) (candidateBase initial + 8#64) 8) :
    ∃ final trace, Replay base (returnPC initial) s trace final ∧ Cursor p initial base 72 final ∧
      final.regs.get? .x10 = some (Discv5.IPLAN.reference
        (Discv5.IPLAN.RISCV64.family (view p (enterSlotLAN s base)) (slotBase p initial i + 72#64))
        (Discv5.IPLAN.RISCV64.address (view p (enterSlotLAN s base)) (slotBase p initial i + 72#64))) ∧
      ∀ r, Discv5.IPLAN.RISCV64.writable r = false → r ≠ .x1 → final.regs.get? r = s.regs.get? r := by
  let u := enterSlotLAN s base
  have call := invoke_slot_lan entry cursor
  obtain ⟨final, childTrace, run, kept, memory, returned, result⟩ := slot_lan_completed entry cursor i within pointer familySame
  have resume : ∃ site ∈ sites, final.regs.get? .PC = some (base + BitVec.ofNat 64 site.offset) := by
    exact ⟨siteAt 72, site_mem 72, returned⟩
  have replay : Replay base (returnPC initial) u (childTrace.map Event.lan) final := by
    simpa using (Replay.lan call.2.2.1 (lan_target_inside entry) run resume (Replay.done final))
  have frame : Frame p initial final := call.2.1.lanFrame kept memory
  have sp : final.regs.get? .x2 = some (stack initial).base :=
    (kept.registers .x2 rfl).trans call.2.2.2.2.1
  have spills : SpillsIntact p initial final := by
    intro j hj k hk
    rw [memory]
    exact call.2.2.2.2.2 j hj k hk
  refine ⟨final, _, call.1.toReplay.append replay, ⟨returned, frame, sp, spills⟩, result, ?_⟩
  intro r untouched notLink
  have notPC : r ≠ .PC := by intro eq; subst r; cases untouched
  have notNext : r ≠ .nextPC := by intro eq; subst r; cases untouched
  rw [kept.registers r untouched]
  unfold enterSlotLAN advanceData
  repeat first | rw [read_put_other _ _ _ _ notPC] | rw [read_put_other _ _ _ _ notNext] |
    rw [read_put_other _ _ _ _ notLink]




theorem lan_reference_stable {p : Placement} {initial u : Machine} {base endpoint : Address}
    (entry : Entry p initial base) (frame : Frame p initial u)
    (span : ∀ i < 24, InputData p initial (endpoint + 8#64 + BitVec.ofNat 64 i)) :
    Discv5.IPLAN.reference (Discv5.IPLAN.RISCV64.family (view p u) endpoint)
        (Discv5.IPLAN.RISCV64.address (view p u) endpoint) =
      Discv5.IPLAN.reference (Discv5.IPLAN.RISCV64.family (view p initial) endpoint)
        (Discv5.IPLAN.RISCV64.address (view p initial) endpoint) := by
  have word (offset : Nat) (bound : offset + 8 ≤ 24) :
      mappedBytes (view p u) (endpoint + 8#64 + BitVec.ofNat 64 offset) 8 =
        mappedBytes (view p initial) (endpoint + 8#64 + BitVec.ofNat 64 offset) 8 := by
    apply mapped_congr
    intro i hi
    apply input_unchanged entry frame
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]
    exact span (offset + i) (by omega)
  have a := word 0 (by decide)
  have b := word 8 (by decide)
  have c := word 16 (by decide)
  simp only [BitVec.add_zero] at a
  have e16 : endpoint + 8#64 + BitVec.ofNat 64 8 = endpoint + 16#64 := by simp [BitVec.add_assoc]
  have e24 : endpoint + 8#64 + BitVec.ofNat 64 16 = endpoint + 24#64 := by simp [BitVec.add_assoc]
  rw [e16] at b
  rw [e24] at c
  simp only [Discv5.IPLAN.RISCV64.family, Discv5.IPLAN.RISCV64.address, a, b, c]

theorem candidate_lan_reference {p : Placement} {initial s : Machine} {base : Address}
    (entry : Entry p initial base) (cursor : Cursor p initial base 35 s) :
    Discv5.IPLAN.reference
        (Discv5.IPLAN.RISCV64.family (view p (enterLAN s base)) (candidateBase initial))
        (Discv5.IPLAN.RISCV64.address (view p (enterLAN s base)) (candidateBase initial)) =
      Discv5.IPLAN.reference (candidate p initial).family (candidate p initial).address := by
  have call := invoke_candidate_lan entry cursor
  have span : ∀ i < 24, InputData p initial (candidateBase initial + 8#64 + BitVec.ofNat 64 i) := by
    intro i hi
    have h := address_span (candidate_loan_valid entry) (off := 0) (width := 24) (by change 0 + 24 ≤ 24; decide) i hi
    exact .inr (.inl (by simpa [candidateLoan] using h))
  exact lan_reference_stable entry call.2.1 span

theorem slot_lan_reference {p : Placement} {initial s : Machine} {base : Address}
    (entry : Entry p initial base) (cursor : Cursor p initial base 71 s) (i : Nat) (within : i < slots) :
    Discv5.IPLAN.reference
        (Discv5.IPLAN.RISCV64.family (view p (enterSlotLAN s base)) (slotBase p initial i + 72#64))
        (Discv5.IPLAN.RISCV64.address (view p (enterSlotLAN s base)) (slotBase p initial i + 72#64)) =
      Discv5.IPLAN.reference (slot p initial i).endpoint.family (slot p initial i).endpoint.address := by
  have call := invoke_slot_lan entry cursor
  have span : ∀ j < 24, InputData p initial (slotBase p initial i + 72#64 + 8#64 + BitVec.ofNat 64 j) := by
    intro j hj
    simpa only [BitVec.add_assoc, show (72#64 + 8#64) = 80#64 from rfl] using slot_input entry i 80 24 within (by decide) j hj
  exact lan_reference_stable entry call.2.1 span


set_option maxRecDepth 4096 in
theorem slot_lan_zero_round {p : Placement} {initial s : Machine} {base : Address}
    (entry : Entry p initial base) (cursor : Cursor p initial base 71 s)
    (i : Nat) (within : i < slots) (total bucketCount bucket count : Address)
    (arg : s.regs.get? .x10 = some (slotBase p initial i + 72#64))
    (pointer : s.regs.get? .x20 = some (slotBase p initial i))
    (totalReg : s.regs.get? .x22 = some total) (bucketReg : s.regs.get? .x23 = some bucketCount)
    (wanted : s.regs.get? .x18 = some bucket) (countReg : s.regs.get? .x21 = some count)
    (familySame : mappedBytes (view p initial) (slotBase p initial i + 80#64) 8 =
      mappedBytes (view p initial) (candidateBase initial + 8#64) 8)
    (nonLAN : Discv5.IPLAN.reference (slot p initial i).endpoint.family (slot p initial i).endpoint.address = 0#64) :
    let scope := ((view p initial).byteAt (slotBase p initial i + 105#64)).zeroExtend 64
    ∃ final trace, Replay base (returnPC initial) s trace final ∧
      Cursor p initial base (if count + (-1 : BitVec 12).signExtend 64 = 0#64 then 80 else 54) final ∧
      final.regs.get? .x20 = some (slotBase p initial i + 448#64) ∧
      final.regs.get? .x21 = some (count + (-1 : BitVec 12).signExtend 64) ∧
      final.regs.get? .x22 = some (total + 1#64) ∧
      final.regs.get? .x23 = some (bucketCount + if scope = bucket then 1#64 else 0#64) ∧
      ∀ r, Discv5.IPLAN.RISCV64.writable r = false → r ≠ .x1 →
        r ≠ .x5 → r ≠ .x20 → r ≠ .x21 → r ≠ .x22 → r ≠ .x23 → final.regs.get? r = s.regs.get? r := by
  obtain ⟨u, tr, run, atResult, value, kept⟩ := slot_lan_run entry cursor i within arg familySame
  rw [slot_lan_reference entry cursor i within, nonLAN] at value
  have branch := scan_lan_result_gate entry atResult 0#64 value
  let v := advance u (sitePC base 73)
  have preserve (r : Register) (hpc : r ≠ .PC) (hn : r ≠ .nextPC)
      (hw : Discv5.IPLAN.RISCV64.writable r = false) (h1 : r ≠ .x1) : v.regs.get? r = s.regs.get? r := by
    unfold v advance
    repeat first | rw [read_put_other _ _ _ _ hpc] | rw [read_put_other _ _ _ _ hn]
    exact kept r hw h1
  have hp := (preserve .x20 (by decide) (by decide) rfl (by decide)).trans pointer
  have hc := (preserve .x21 (by decide) (by decide) rfl (by decide)).trans countReg
  have ht := (preserve .x22 (by decide) (by decide) rfl (by decide)).trans totalReg
  have hb := (preserve .x23 (by decide) (by decide) rfl (by decide)).trans bucketReg
  have hw := (preserve .x18 (by decide) (by decide) rfl (by decide)).trans wanted
  obtain ⟨t, tail, run', atNext, hp', hc', ht', hb', kept'⟩ :=
    counted_slot_round entry branch.2 i within total bucketCount bucket count hp ht hb hw hc
  refine ⟨t, _, run.append (branch.1.toReplay.append run'.toReplay), atNext, hp', hc', ht', hb', ?_⟩
  intro r hwritable h1 h5 h20 h21 h22 h23
  have hpc : r ≠ .PC := by intro eq; subst r; cases hwritable
  have hn : r ≠ .nextPC := by intro eq; subst r; cases hwritable
  exact (kept' r hpc hn h5 h20 h21 h22 h23).trans (preserve r hpc hn hwritable h1)


set_option maxRecDepth 4096 in
theorem slot_lan_nonzero_round {p : Placement} {initial s : Machine} {base : Address}
    (entry : Entry p initial base) (cursor : Cursor p initial base 71 s)
    (i : Nat) (within : i < slots) (count : Address)
    (arg : s.regs.get? .x10 = some (slotBase p initial i + 72#64))
    (pointer : s.regs.get? .x20 = some (slotBase p initial i)) (countReg : s.regs.get? .x21 = some count)
    (familySame : mappedBytes (view p initial) (slotBase p initial i + 80#64) 8 =
      mappedBytes (view p initial) (candidateBase initial + 8#64) 8)
    (isLAN : Discv5.IPLAN.reference (slot p initial i).endpoint.family (slot p initial i).endpoint.address ≠ 0#64) :
    ∃ final trace, Replay base (returnPC initial) s trace final ∧
      Cursor p initial base (if count + (-1 : BitVec 12).signExtend 64 = 0#64 then 80 else 54) final ∧
      final.regs.get? .x20 = some (slotBase p initial i + 448#64) ∧
      final.regs.get? .x21 = some (count + (-1 : BitVec 12).signExtend 64) ∧
      ∀ r, Discv5.IPLAN.RISCV64.writable r = false → r ≠ .x1 →
        r ≠ .x20 → r ≠ .x21 → final.regs.get? r = s.regs.get? r := by
  obtain ⟨u, tr, run, atResult, value, kept⟩ := slot_lan_run entry cursor i within arg familySame
  rw [slot_lan_reference entry cursor i within] at value
  let result := Discv5.IPLAN.reference (slot p initial i).endpoint.family (slot p initial i).endpoint.address
  have branch := scan_lan_result_gate entry atResult result value
  rw [if_neg isLAN] at branch
  let v := advance u (sitePC base 77)
  have preserve (r : Register) (hpc : r ≠ .PC) (hn : r ≠ .nextPC)
      (hw : Discv5.IPLAN.RISCV64.writable r = false) (h1 : r ≠ .x1) : v.regs.get? r = s.regs.get? r := by
    unfold v advance
    repeat first | rw [read_put_other _ _ _ _ hpc] | rw [read_put_other _ _ _ _ hn]
    exact kept r hw h1
  have hp := (preserve .x20 (by decide) (by decide) rfl (by decide)).trans pointer
  have hc := (preserve .x21 (by decide) (by decide) rfl (by decide)).trans countReg
  obtain ⟨t, tail, run', atNext, hp', hc', kept'⟩ := finish_scan_iteration entry branch.2 _ count hp hc
  refine ⟨t, _, run.append (branch.1.toReplay.append run'.toReplay), atNext, hp', hc', ?_⟩
  intro r hw h1 h20 h21
  have hpc : r ≠ .PC := by intro eq; subst r; cases hw
  have hn : r ≠ .nextPC := by intro eq; subst r; cases hw
  exact (kept' r hpc hn h20 h21).trans (preserve r hpc hn hw h1)


theorem disabled_scan_lan_to_argument {p : Placement} {initial s : Machine} {base : Address}
    (entry : Entry p initial base) (cursor : Cursor p initial base 65 s)
    (state : s.regs.get? .x25 = some (stateBase p initial))
    (disabled : mappedBytes (view p initial) ((stateBase p initial + 0x828#64) + (0 : BitVec 12).signExtend 64) 8 = 0#64) :
    ∃ t trace, BodyReplay base (returnPC initial) s trace t ∧ Cursor p initial base 70 t ∧
      ∀ r, r ≠ .PC → r ≠ .nextPC → r ≠ .x17 → r ≠ .x5 → t.regs.get? r = s.regs.get? r := by
  obtain ⟨u, tr, run, atLoad, address, _, kept⟩ := scan_lan_address entry cursor state
  let location := (stateBase p initial + 0x828#64) + (0 : BitVec 12).signExtend 64
  let value := mappedBytes (view p initial) location 8
  let v := advanceData u (sitePC base 69) .x5 value
  have load := scan_read_lan_policy entry atLoad address
  have known : v.regs.get? .x5 = some value := written_value _ _ (by decide)
  have branch := scan_lan_policy_gate entry load.2 value known
  rw [if_pos disabled] at branch
  let t := advance v (sitePC base 70)
  refine ⟨t, _, run.append (load.1.append branch.1), branch.2, ?_⟩
  intro r hpc hn h17 h5
  unfold t v advance advanceData
  repeat first | rw [read_put_other _ _ _ _ hpc] | rw [read_put_other _ _ _ _ hn] | rw [read_put_other _ _ _ _ h5]
  exact kept r hpc hn h17




theorem disabled_scan_lan_to_call {p : Placement} {initial s : Machine} {base : Address}
    (entry : Entry p initial base) (cursor : Cursor p initial base 65 s)
    (i : Nat) (state : s.regs.get? .x25 = some (stateBase p initial))
    (pointer : s.regs.get? .x20 = some (slotBase p initial i))
    (disabled : mappedBytes (view p initial) ((stateBase p initial + 0x828#64) + (0 : BitVec 12).signExtend 64) 8 = 0#64) :
    ∃ t trace, BodyReplay base (returnPC initial) s trace t ∧ Cursor p initial base 71 t ∧
      t.regs.get? .x10 = some (slotBase p initial i + 72#64) ∧
      ∀ r, r ≠ .PC → r ≠ .nextPC → r ≠ .x17 → r ≠ .x5 → r ≠ .x10 → t.regs.get? r = s.regs.get? r := by
  obtain ⟨u, tr, run, atArgument, kept⟩ := disabled_scan_lan_to_argument entry cursor state disabled
  have hp := (kept .x20 (by decide) (by decide) (by decide) (by decide)).trans pointer
  have argument := slot_lan_argument entry atArgument _ hp
  let t := advanceData u (sitePC base 71) .x10 (slotBase p initial i + 72#64)
  refine ⟨t, _, run.append argument.1, argument.2, written_value _ _ (by decide), ?_⟩
  intro r hpc hn h17 h5 h10
  unfold t advanceData
  repeat first | rw [read_put_other _ _ _ _ hpc] | rw [read_put_other _ _ _ _ hn] | rw [read_put_other _ _ _ _ h10]
  exact kept r hpc hn h17 h5


set_option maxRecDepth 4096 in
theorem disabled_scan_nonLAN_round {p : Placement} {initial s : Machine} {base : Address}
    (entry : Entry p initial base) (cursor : Cursor p initial base 65 s)
    (i : Nat) (within : i < slots) (total bucketCount bucket count : Address)
    (state : s.regs.get? .x25 = some (stateBase p initial))
    (pointer : s.regs.get? .x20 = some (slotBase p initial i))
    (totalReg : s.regs.get? .x22 = some total) (bucketReg : s.regs.get? .x23 = some bucketCount)
    (wanted : s.regs.get? .x18 = some bucket) (countReg : s.regs.get? .x21 = some count)
    (familySame : mappedBytes (view p initial) (slotBase p initial i + 80#64) 8 =
      mappedBytes (view p initial) (candidateBase initial + 8#64) 8)
    (disabled : mappedBytes (view p initial) ((stateBase p initial + 0x828#64) + (0 : BitVec 12).signExtend 64) 8 = 0#64)
    (nonLAN : Discv5.IPLAN.reference (slot p initial i).endpoint.family (slot p initial i).endpoint.address = 0#64) :
    let scope := ((view p initial).byteAt (slotBase p initial i + 105#64)).zeroExtend 64
    ∃ final trace, Replay base (returnPC initial) s trace final ∧
      Cursor p initial base (if count + (-1 : BitVec 12).signExtend 64 = 0#64 then 80 else 54) final ∧
      final.regs.get? .x20 = some (slotBase p initial i + 448#64) ∧
      final.regs.get? .x21 = some (count + (-1 : BitVec 12).signExtend 64) ∧
      final.regs.get? .x22 = some (total + 1#64) ∧
      final.regs.get? .x23 = some (bucketCount + if scope = bucket then 1#64 else 0#64) ∧
      ∀ r, Discv5.IPLAN.RISCV64.writable r = false → r ≠ .x1 →
        r ≠ .x17 → r ≠ .x20 → r ≠ .x21 → r ≠ .x22 → r ≠ .x23 → final.regs.get? r = s.regs.get? r := by
  obtain ⟨u, tr, run, atCall, arg, kept⟩ := disabled_scan_lan_to_call entry cursor i state pointer disabled
  have hp := (kept .x20 (by decide) (by decide) (by decide) (by decide) (by decide)).trans pointer
  have hc := (kept .x21 (by decide) (by decide) (by decide) (by decide) (by decide)).trans countReg
  have ht := (kept .x22 (by decide) (by decide) (by decide) (by decide) (by decide)).trans totalReg
  have hb := (kept .x23 (by decide) (by decide) (by decide) (by decide) (by decide)).trans bucketReg
  have hw := (kept .x18 (by decide) (by decide) (by decide) (by decide) (by decide)).trans wanted
  obtain ⟨t, tail, run', atNext, hp', hc', ht', hb', kept'⟩ :=
    slot_lan_zero_round entry atCall i within total bucketCount bucket count arg hp ht hb hw hc familySame nonLAN
  refine ⟨t, _, run.toReplay.append run', atNext, hp', hc', ht', hb', ?_⟩
  intro r hwritable h1 h17 h20 h21 h22 h23
  have hpc : r ≠ .PC := by intro eq; subst r; cases hwritable
  have hn : r ≠ .nextPC := by intro eq; subst r; cases hwritable
  have h5 : r ≠ .x5 := by intro eq; subst r; cases hwritable
  have h10 : r ≠ .x10 := by intro eq; subst r; cases hwritable
  exact (kept' r hwritable h1 h5 h20 h21 h22 h23).trans (kept r hpc hn h17 h5 h10)

set_option maxRecDepth 4096 in
theorem disabled_scan_LAN_round {p : Placement} {initial s : Machine} {base : Address}
    (entry : Entry p initial base) (cursor : Cursor p initial base 65 s)
    (i : Nat) (within : i < slots) (count : Address)
    (state : s.regs.get? .x25 = some (stateBase p initial))
    (pointer : s.regs.get? .x20 = some (slotBase p initial i)) (countReg : s.regs.get? .x21 = some count)
    (familySame : mappedBytes (view p initial) (slotBase p initial i + 80#64) 8 =
      mappedBytes (view p initial) (candidateBase initial + 8#64) 8)
    (disabled : mappedBytes (view p initial) ((stateBase p initial + 0x828#64) + (0 : BitVec 12).signExtend 64) 8 = 0#64)
    (isLAN : Discv5.IPLAN.reference (slot p initial i).endpoint.family (slot p initial i).endpoint.address ≠ 0#64) :
    ∃ final trace, Replay base (returnPC initial) s trace final ∧
      Cursor p initial base (if count + (-1 : BitVec 12).signExtend 64 = 0#64 then 80 else 54) final ∧
      final.regs.get? .x20 = some (slotBase p initial i + 448#64) ∧
      final.regs.get? .x21 = some (count + (-1 : BitVec 12).signExtend 64) ∧
      ∀ r, Discv5.IPLAN.RISCV64.writable r = false → r ≠ .x1 →
        r ≠ .x17 → r ≠ .x20 → r ≠ .x21 → final.regs.get? r = s.regs.get? r := by
  obtain ⟨u, tr, run, atCall, arg, kept⟩ := disabled_scan_lan_to_call entry cursor i state pointer disabled
  have hp := (kept .x20 (by decide) (by decide) (by decide) (by decide) (by decide)).trans pointer
  have hc := (kept .x21 (by decide) (by decide) (by decide) (by decide) (by decide)).trans countReg
  obtain ⟨t, tail, run', atNext, hp', hc', kept'⟩ := slot_lan_nonzero_round entry atCall i within count arg hp hc familySame isLAN
  refine ⟨t, _, run.toReplay.append run', atNext, hp', hc', ?_⟩
  intro r hw h1 h17 h20 h21
  have hpc : r ≠ .PC := by intro eq; subst r; cases hw
  have hn : r ≠ .nextPC := by intro eq; subst r; cases hw
  have h5 : r ≠ .x5 := by intro eq; subst r; cases hw
  have h10 : r ≠ .x10 := by intro eq; subst r; cases hw
  exact (kept' r hw h1 h20 h21).trans (kept r hpc hn h17 h5 h10)


set_option maxRecDepth 4096 in
theorem active_prefix_match_to_LANpolicy {p : Placement} {initial s : Machine} {base : Address}
    (entry : Entry p initial base) (cursor : Cursor p initial base 54 s)
    (i : Nat) (within : i < slots) (plen excluded : Address) (bits : plen.toNat ≤ 128)
    (slotReg : s.regs.get? .x20 = some (slotBase p initial i))
    (excludedReg : s.regs.get? .x19 = some excluded)
    (candidateReg : s.regs.get? .x9 = some (candidateBase initial))
    (prefixReg : s.regs.get? .x24 = some plen)
    (active : (view p initial).byteAt (slotBase p initial i + 104#64) ≠ 0#8)
    (different : slotBase p initial i ≠ excluded)
    (familySame : mappedBytes (view p initial) (slotBase p initial i + 80#64) 8 =
      mappedBytes (view p initial) (candidateBase initial + 8#64) 8)
    (same : Discv5.Reference.prefixEqual (slot p initial i).endpoint.byte (candidate p initial).byte plen.toNat ≠ 0#64) :
    ∃ final trace, Replay base (returnPC initial) s trace final ∧ Cursor p initial base 65 final ∧
      ∀ r, Discv5.Model.PrefixEqual.RISCV64.writable r = false → r ≠ .x1 →
        r ≠ .x5 → r ≠ .x6 → final.regs.get? r = s.regs.get? r := by
  obtain ⟨u, tr, run, atPrefix, kept⟩ := active_family_match_to_prefix entry cursor i within excluded slotReg excludedReg candidateReg active different familySame
  have hp := (kept .x20 (by decide) (by decide) (by decide) (by decide)).trans slotReg
  have hc := (kept .x9 (by decide) (by decide) (by decide) (by decide)).trans candidateReg
  have hplen := (kept .x24 (by decide) (by decide) (by decide) (by decide)).trans prefixReg
  obtain ⟨v, tail, run', atResult, result, preserved⟩ := prefix_from_slot entry atPrefix i within plen bits hp hc hplen
  have gate := prefix_result_gate entry atResult _ result
  rw [if_neg same] at gate
  let t := advance v (sitePC base 65)
  refine ⟨t, _, run.toReplay.append (run'.append gate.1.toReplay), gate.2, ?_⟩
  intro r hw h1 h5 h6
  have hpc : r ≠ .PC := by intro eq; subst r; cases hw
  have hn : r ≠ .nextPC := by intro eq; subst r; cases hw
  unfold t advance
  repeat first | rw [read_put_other _ _ _ _ hpc] | rw [read_put_other _ _ _ _ hn]
  exact (preserved r hw h1).trans (kept r hpc hn h5 h6)


set_option maxRecDepth 4096 in
theorem active_prefix_nonLAN_round {p : Placement} {initial s : Machine} {base : Address}
    (entry : Entry p initial base) (cursor : Cursor p initial base 54 s)
    (i : Nat) (within : i < slots) (plen excluded total bucketCount bucket count : Address) (bits : plen.toNat ≤ 128)
    (slotReg : s.regs.get? .x20 = some (slotBase p initial i)) (excludedReg : s.regs.get? .x19 = some excluded)
    (candidateReg : s.regs.get? .x9 = some (candidateBase initial)) (prefixReg : s.regs.get? .x24 = some plen)
    (state : s.regs.get? .x25 = some (stateBase p initial)) (totalReg : s.regs.get? .x22 = some total)
    (bucketReg : s.regs.get? .x23 = some bucketCount) (wanted : s.regs.get? .x18 = some bucket)
    (countReg : s.regs.get? .x21 = some count)
    (active : (view p initial).byteAt (slotBase p initial i + 104#64) ≠ 0#8)
    (different : slotBase p initial i ≠ excluded)
    (familySame : mappedBytes (view p initial) (slotBase p initial i + 80#64) 8 = mappedBytes (view p initial) (candidateBase initial + 8#64) 8)
    (same : Discv5.Reference.prefixEqual (slot p initial i).endpoint.byte (candidate p initial).byte plen.toNat ≠ 0#64)
    (disabled : mappedBytes (view p initial) ((stateBase p initial + 0x828#64) + (0 : BitVec 12).signExtend 64) 8 = 0#64)
    (nonLAN : Discv5.IPLAN.reference (slot p initial i).endpoint.family (slot p initial i).endpoint.address = 0#64) :
    let scope := ((view p initial).byteAt (slotBase p initial i + 105#64)).zeroExtend 64
    ∃ final trace, Replay base (returnPC initial) s trace final ∧
      Cursor p initial base (if count + (-1 : BitVec 12).signExtend 64 = 0#64 then 80 else 54) final ∧
      final.regs.get? .x20 = some (slotBase p initial i + 448#64) ∧ final.regs.get? .x21 = some (count + (-1 : BitVec 12).signExtend 64) ∧
      final.regs.get? .x22 = some (total + 1#64) ∧ final.regs.get? .x23 = some (bucketCount + if scope = bucket then 1#64 else 0#64) ∧
      ∀ r, Discv5.Model.PrefixEqual.RISCV64.writable r = false → Discv5.IPLAN.RISCV64.writable r = false → r ≠ .x1 →
        r ≠ .x17 → r ≠ .x20 → r ≠ .x21 → r ≠ .x22 → r ≠ .x23 → final.regs.get? r = s.regs.get? r := by
  obtain ⟨u, tr, run, atPolicy, kept⟩ := active_prefix_match_to_LANpolicy entry cursor i within plen excluded bits slotReg excludedReg candidateReg prefixReg active different familySame same
  have hp := (kept .x20 rfl (by decide) (by decide) (by decide)).trans slotReg
  have hc := (kept .x21 rfl (by decide) (by decide) (by decide)).trans countReg
  have hs := (kept .x25 rfl (by decide) (by decide) (by decide)).trans state
  have ht := (kept .x22 rfl (by decide) (by decide) (by decide)).trans totalReg
  have hb := (kept .x23 rfl (by decide) (by decide) (by decide)).trans bucketReg
  have hw := (kept .x18 rfl (by decide) (by decide) (by decide)).trans wanted
  obtain ⟨t, tail, run', atNext, hp', hc', ht', hb', kept'⟩ := disabled_scan_nonLAN_round entry atPolicy i within total bucketCount bucket count hs hp ht hb hw hc familySame disabled nonLAN
  refine ⟨t, _, run.append run', atNext, hp', hc', ht', hb', ?_⟩
  intro r wp wl h1 h17 h20 h21 h22 h23
  have h5 : r ≠ .x5 := by intro eq; subst r; cases wp
  have h6 : r ≠ .x6 := by intro eq; subst r; cases wp
  exact (kept' r wl h1 h17 h20 h21 h22 h23).trans (kept r wp h1 h5 h6)

set_option maxRecDepth 4096 in
theorem active_prefix_LAN_round {p : Placement} {initial s : Machine} {base : Address}
    (entry : Entry p initial base) (cursor : Cursor p initial base 54 s)
    (i : Nat) (within : i < slots) (plen excluded count : Address) (bits : plen.toNat ≤ 128)
    (slotReg : s.regs.get? .x20 = some (slotBase p initial i)) (excludedReg : s.regs.get? .x19 = some excluded)
    (candidateReg : s.regs.get? .x9 = some (candidateBase initial)) (prefixReg : s.regs.get? .x24 = some plen)
    (state : s.regs.get? .x25 = some (stateBase p initial)) (countReg : s.regs.get? .x21 = some count)
    (active : (view p initial).byteAt (slotBase p initial i + 104#64) ≠ 0#8) (different : slotBase p initial i ≠ excluded)
    (familySame : mappedBytes (view p initial) (slotBase p initial i + 80#64) 8 = mappedBytes (view p initial) (candidateBase initial + 8#64) 8)
    (same : Discv5.Reference.prefixEqual (slot p initial i).endpoint.byte (candidate p initial).byte plen.toNat ≠ 0#64)
    (disabled : mappedBytes (view p initial) ((stateBase p initial + 0x828#64) + (0 : BitVec 12).signExtend 64) 8 = 0#64)
    (isLAN : Discv5.IPLAN.reference (slot p initial i).endpoint.family (slot p initial i).endpoint.address ≠ 0#64) :
    ∃ final trace, Replay base (returnPC initial) s trace final ∧
      Cursor p initial base (if count + (-1 : BitVec 12).signExtend 64 = 0#64 then 80 else 54) final ∧
      final.regs.get? .x20 = some (slotBase p initial i + 448#64) ∧ final.regs.get? .x21 = some (count + (-1 : BitVec 12).signExtend 64) ∧
      ∀ r, Discv5.Model.PrefixEqual.RISCV64.writable r = false → Discv5.IPLAN.RISCV64.writable r = false → r ≠ .x1 →
        r ≠ .x17 → r ≠ .x20 → r ≠ .x21 → final.regs.get? r = s.regs.get? r := by
  obtain ⟨u, tr, run, atPolicy, kept⟩ := active_prefix_match_to_LANpolicy entry cursor i within plen excluded bits slotReg excludedReg candidateReg prefixReg active different familySame same
  have hp := (kept .x20 rfl (by decide) (by decide) (by decide)).trans slotReg
  have hc := (kept .x21 rfl (by decide) (by decide) (by decide)).trans countReg
  have hs := (kept .x25 rfl (by decide) (by decide) (by decide)).trans state
  obtain ⟨t, tail, run', atNext, hp', hc', kept'⟩ := disabled_scan_LAN_round entry atPolicy i within count hs hp hc familySame disabled isLAN
  refine ⟨t, _, run.append run', atNext, hp', hc', ?_⟩
  intro r wp wl h1 h17 h20 h21
  have h5 : r ≠ .x5 := by intro eq; subst r; cases wp
  have h6 : r ≠ .x6 := by intro eq; subst r; cases wp
  exact (kept' r wl h1 h17 h20 h21).trans (kept r wp h1 h5 h6)


theorem candidate_LAN_exit {p : Placement} {initial s : Machine} {base : Address}
    (entry : Entry p initial base) (cursor : Cursor p initial base 35 s)
    (candidateReg : s.regs.get? .x10 = some (candidateBase initial))
    (isLAN : Discv5.IPLAN.reference (candidate p initial).family (candidate p initial).address ≠ 0#64) :
    ∃ final trace, Replay base (returnPC initial) s trace final ∧ Frame p initial final ∧
      final.regs.get? .PC = some (returnPC initial) ∧ final.regs.get? .x10 = some 1#64 ∧
      final.regs.get? .x2 = initial.regs.get? .x2 ∧
      (∀ i < 13, Discv5.Bucket.RISCV64.savedGpr final i = Discv5.Bucket.RISCV64.savedGpr initial i) := by
  obtain ⟨u, tr, run, atResult, result, kept⟩ := candidate_lan_run entry cursor candidateReg
  rw [candidate_lan_reference entry cursor] at result
  let value := Discv5.IPLAN.reference (candidate p initial).family (candidate p initial).address
  have gate := candidate_lan_result_gate entry atResult value result
  rw [if_neg isLAN] at gate
  obtain ⟨final, tail, exit, frame, pc, value, sp, saved⟩ := disabled_exit entry gate.2
  exact ⟨final, _, run.append (gate.1.toReplay.append exit.toReplay), frame, pc, value, sp, saved⟩


theorem candidate_nonLAN_continue {p : Placement} {initial s : Machine} {base : Address}
    (entry : Entry p initial base) (cursor : Cursor p initial base 35 s)
    (candidateReg : s.regs.get? .x10 = some (candidateBase initial))
    (nonLAN : Discv5.IPLAN.reference (candidate p initial).family (candidate p initial).address = 0#64) :
    ∃ final trace, Replay base (returnPC initial) s trace final ∧ Cursor p initial base 37 final ∧
      ∀ r, Discv5.IPLAN.RISCV64.writable r = false → r ≠ .x1 → final.regs.get? r = s.regs.get? r := by
  obtain ⟨u, tr, run, atResult, result, kept⟩ := candidate_lan_run entry cursor candidateReg
  rw [candidate_lan_reference entry cursor, nonLAN] at result
  have gate := candidate_lan_result_gate entry atResult 0#64 result
  let t := advance u (sitePC base 37)
  refine ⟨t, _, run.append gate.1.toReplay, gate.2, ?_⟩
  intro r hw h1
  have hpc : r ≠ .PC := by intro eq; subst r; cases hw
  have hn : r ≠ .nextPC := by intro eq; subst r; cases hw
  unfold t advance
  repeat first | rw [read_put_other _ _ _ _ hpc] | rw [read_put_other _ _ _ _ hn]
  exact kept r hw h1

end Discv5.IPFits.RISCV64
