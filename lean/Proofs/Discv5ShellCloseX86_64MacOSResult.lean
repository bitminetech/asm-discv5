import Proofs.Discv5ShellCloseX86_64MacOSPublic

namespace Discv5.ShellClose.X86_64.MacOS

open X86 Discv5.Baseline
open Discv5.ShellClose.Linux (Socket DescriptorTable closed slot release reference Owns)
open Discv5.ShellClose.MacOS (Completion Binding)
open Discv5.Bucket.X86_64 (spillAddress spillRegister spills spill_one_less read_write_word)
open Discv5.ShellClose.X86_64.Linux (zeroStatus)
open Discv5.ENREndpoint.X86_64 (region_offset)

set_option maxRecDepth 5500
set_option maxHeartbeats 3500000

theorem terminal_mem (s u : Cpu)
    (pc : u.rip = resume s.rip) (sp : u.regs.rsp = spillAddress s 7)
    (live : u.ms = none) :
    (finalReturn s u).mem = u.mem := by
  let z := zeroStatus u
  let v := undoAlign z
  have facts := zeroFacts u
  have site : v.rip = (wrap 16).address s.rip := by
    change z.rip + 4 = s.rip + 46
    rw [facts.2.2.2.1, pc]
    change s.rip + 40 + 2 + 4 = _
    simp only [BitVec.add_assoc]
    rfl
  have stack : v.regs.rsp = spillAddress s 6 := by
    change z.regs.rsp + 8#64 = _
    rw [facts.2.2.1, sp, ← show spillAddress s 6 - 8#64 = spillAddress s 7 from spill_one_less _ _,
      BitVec.sub_add_cancel]
  exact (pop_properties s v site stack (facts.1.trans live) 6 (by decide)).2.1.trans facts.2.1

theorem terminal_zero (s u : Cpu)
    (pc : u.rip = resume s.rip) (sp : u.regs.rsp = spillAddress s 7)
    (live : u.ms = none) :
    (finalReturn s u).regs.rax = 0 := by
  let z := zeroStatus u
  let v := undoAlign z
  have facts := zeroFacts u
  have site : v.rip = (wrap 16).address s.rip := by
    change z.rip + 4 = s.rip + 46
    rw [facts.2.2.2.1, pc]
    change s.rip + 40 + 2 + 4 = _
    simp only [BitVec.add_assoc]
    rfl
  have stack : v.regs.rsp = spillAddress s 6 := by
    change z.regs.rsp + 8#64 = _
    rw [facts.2.2.1, sp, ← show spillAddress s 6 - 8#64 = spillAddress s 7 from spill_one_less _ _,
      BitVec.sub_add_cancel]
  exact (pops_rax s v site stack (facts.1.trans live) 6 (by decide)).trans facts.2.2.2.2

theorem owned_slot {g : Grants} {loader : Loader} {owned : Option Socket} {table : DescriptorTable}
    {s : Cpu} (entry : Entry g loader owned table s) :
    (closeMemory loader s).readSize .q s.regs.rdi = closed := by
  have contextStack := (frameAwayRead entry).1
  have ctxNotStack (m : Mem) (value : Val) {n : Nat} (lo : 0 < n) (hi : n ≤ 10) :
      (m.writeSize .q (spillAddress s n) value).readSize .q s.regs.rdi = m.readSize .q s.regs.rdi := by
    apply wordApart
    intro i fi j fj eq
    have inside := slotInside entry lo hi fj
    rw [← eq] at inside
    exact contextStack _ (ctxIn (ctxByte entry fi)) inside
  have mcall : (callMemory s).readSize .q s.regs.rdi = closed := by
    unfold callMemory
    rw [ctxNotStack _ _ (by decide) (by decide)]
    exact read_write_word ..
  cases mode : loader.binding with
  | resolved => simpa only [closeMemory, mode] using mcall
  | unresolved =>
    simp only [closeMemory, mode, lateMemory, helperMemory, indexMemory]
    rw [wordApart]
    · rw [ctxNotStack _ _ (by decide) (by decide), ctxNotStack _ _ (by decide) (by decide)]
      exact mcall
    · intro i fi j fj eq
      have valid := entry.stable (slotRegion s) (by simp [slotRegion, allowedRead, loaderData])
      have inside : (slotRegion s).Contains (lazySlot s.rip + BitVec.ofNat 64 j) := region_offset _ valid _ fj
      rw [← eq] at inside
      exact layout_disjoint entry 4 7 (by change _ < 9; decide) (by change _ < 9; decide)
        (by decide) _ (ctxIn (ctxByte entry fi)) inside

theorem terminal_slot {g : Grants} {loader : Loader} {owned : Option Socket} {table : DescriptorTable}
    {s : Cpu} (entry : Entry g loader owned table s) (regs : Registers) (c : Completion) :
    (terminal loader regs c s).mem.readSize .q s.regs.rdi = closed := by
  have facts := readyFacts entry regs c
  unfold terminal
  rw [terminal_mem _ _ facts.2.2.1 facts.2.2.2 facts.1]
  by_cases h : found s = closed
  · rw [ready, if_pos h, (afterBranchFacts entry).2.1, contextAfterSpills entry]
    exact h
  · rw [ready, if_neg h]
    change (atClose loader regs s).mem.readSize .q s.regs.rdi = closed
    rw [(closeFacts entry regs).2.1]
    exact owned_slot entry

theorem fd32 {table : DescriptorTable} {socket : Socket} (owns : Owns table (some socket)) :
    Value.trunc .d socket.fd = socket.fd := by
  apply BitVec.eq_of_toNat_eq
  have hi := owns.1
  change (socket.fd &&& 0xffffffff#64).toNat = socket.fd.toNat
  rw [BitVec.toNat_and]
  change socket.fd.toNat &&& (2^32 - 1) = _
  rw [Nat.and_two_pow_sub_one_eq_mod, Nat.mod_eq_of_lt (by omega)]

theorem owned_not_closed {table : DescriptorTable} {socket : Socket} (owns : Owns table (some socket)) :
    socket.fd ≠ closed := by
  intro h
  have bound := owns.1
  rw [h] at bound
  exact (by decide : ¬ closed.toNat < 2^31) bound

theorem observations {g : Grants} {loader : Loader} {owned : Option Socket} {table : DescriptorTable}
    {regs : Registers} {c : Completion} {s : Cpu} (entry : Entry g loader owned table s) :
    (trace loader regs c s).filterMap finds = owned.elim [] (fun sc => [sc.fd]) := by
  rw [trace_public entry]
  have value : found s = slot owned := entry.descriptor
  rw [value]
  cases owned with
  | none =>
    simp [publicTrace, publicPath, publicHead, publicTail, eventAt, finds, slot,
      List.filterMap_map, Function.comp_def]
  | some socket =>
    have fd := fd32 entry.owns
    have openSocket := owned_not_closed entry.owns
    cases mode : loader.binding <;>
      simp [publicTrace, publicPath, publicHead, publicTail, eventAt, finds, slot, mode, fd, openSocket,
        List.filterMap_map, Function.comp_def]

end Discv5.ShellClose.X86_64.MacOS
