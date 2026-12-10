import Proofs.Discv5NodeAddX86_64Branch

set_option maxRecDepth 4000

namespace Discv5.NodeAdd.X86_64
open X86 Discv5.Baseline
open Discv5.Bucket.X86_64 (writeN_outside read_word_unchanged read_write_word)

theorem slot_nat {g : Grants} {s : Cpu} (entry : Entry g s enr) {n : Nat} (bound : n ≤ 24) :
    (spillAddress s n).toNat = s.regs.rsp.toNat - 8 * n := by
  have enough := entry.stackLower
  have v : (BitVec.ofNat 64 (8 * n)).toNat = 8 * n := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  rw [spillAddress, BitVec.toNat_sub_of_le (by change (BitVec.ofNat 64 (8 * n)).toNat ≤ s.regs.rsp.toNat; rw [v]; omega), v]

theorem slots_separate {g : Grants} {s : Cpu} (entry : Entry g s enr) {i k : Nat}
    (one : 0 < i) (two : 0 < k) (first : i ≤ 24) (second : k ≤ 24) (distinct : i ≠ k) :
    ∀ j < 8, ∀ q < 8,
      spillAddress s i + BitVec.ofNat 64 j ≠ spillAddress s k + BitVec.ofNat 64 q := by
  intro j hj q hq equal
  have h := congrArg BitVec.toNat equal
  have natI := slot_nat entry first
  have natK := slot_nat entry second
  have stackFits := s.regs.rsp.isLt
  have stackLower := entry.stackLower
  rw [BitVec.toNat_add, BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
    natI, natK, Nat.mod_eq_of_lt (show j < 2^64 by omega), Nat.mod_eq_of_lt (show q < 2^64 by omega),
    Nat.mod_eq_of_lt (show s.regs.rsp.toNat - 8 * i + j < 2^64 by omega),
    Nat.mod_eq_of_lt (show s.regs.rsp.toNat - 8 * k + q < 2^64 by omega)] at h
  omega

private theorem read_other_slot {g : Grants} {s : Cpu} (entry : Entry g s enr) (memory : Mem)
    (value : Val) {i k : Nat} (one : 0 < i) (two : 0 < k)
    (first : i ≤ 24) (second : k ≤ 24) (distinct : i ≠ k) :
    (memory.writeSize .q (spillAddress s k) value).readSize .q (spillAddress s i) =
      memory.readSize .q (spillAddress s i) := by
  apply read_word_unchanged
  intro j hj
  exact writeN_outside memory _ _ value 8 (slots_separate entry one two first second distinct j hj)

theorem saved_word {g : Grants} {s : Cpu} (entry : Entry g s enr) (n : Nat) (room : n ≤ 6)
    {i : Nat} (used : i < n) :
    (spills s n).readSize .q (spillAddress s (i + 1)) = s.regs.get (spillRegister i) := by
  induction n with
  | zero => omega
  | succ n ih =>
    unfold spills
    by_cases newest : i = n
    · subst i
      exact read_write_word _ _ _
    · rw [read_other_slot entry _ _ (by omega) (by omega) (by omega) (by omega) (by omega)]
      exact ih (by omega) (by omega)

theorem call_saved_word {g : Grants} {s : Cpu} (entry : Entry g s enr) {i : Nat} (used : i < 6) :
    (endpointCallState s).mem.readSize .q (spillAddress s (i + 1)) = s.regs.get (spillRegister i) := by
  change ((spills s 6).writeSize .q ((setup5 s).regs.rsp - 8#64) _).readSize .q _ = _
  rw [(setup_registers s).2.2.2.2.2]
  rw [BitVec.sub_sub]
  change ((spills s 6).writeSize .q (spillAddress s 12) _).readSize .q _ = _
  rw [read_other_slot entry _ _ (by omega) (by omega) (by omega) (by omega) (by omega)]
  exact saved_word entry 6 (by omega) used

theorem saved_outside_output {g : Grants} {s : Cpu} (entry : Entry g s enr)
    {i j : Nat} (iBound : i < 6) (jBound : j < 8) :
    ¬(Discv5.ENREndpoint.X86_64.output (endpointCallState s)).Contains
      (spillAddress s (i + 1) + BitVec.ofNat 64 j) := by
  rw [(endpoint_regions s).2.2.1]
  have low := entry.stackLower
  have top := s.regs.rsp.isLt
  have pos := slot_nat entry (n := i+1) (by omega)
  have start : (s.regs.rsp - 88#64).toNat = s.regs.rsp.toNat - 88 := by
    rw [BitVec.toNat_sub_of_le (by change 88 ≤ s.regs.rsp.toNat; omega)]
    rfl
  intro h
  change (s.regs.rsp - 88#64).toNat ≤ (spillAddress s (i+1) + BitVec.ofNat 64 j).toNat ∧
    (spillAddress s (i+1) + BitVec.ofNat 64 j).toNat < (s.regs.rsp - 88#64).toNat + 32 at h
  rw [start, BitVec.toNat_add, pos, BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt (show j < 2^64 by omega),
    Nat.mod_eq_of_lt (show s.regs.rsp.toNat - 8 * (i+1) + j < 2^64 by omega)] at h
  omega

theorem returned_saved_word {g : Grants} {s t : Cpu} (entry : Entry g s enr)
    (run : Discv5.ENREndpoint.X86_64.Run (endpointCallState s) t) {i : Nat} (used : i < 6) :
    t.mem.readSize .q (spillAddress s (i+1)) = s.regs.get (spillRegister i) := by
  rw [← call_saved_word entry used]
  apply read_word_unchanged
  intro j hj
  exact run.2.1 _ (saved_outside_output entry used hj)

theorem returned_return_slot {g : Grants} {s t : Cpu} (entry : Entry g s enr)
    (run : Discv5.ENREndpoint.X86_64.Run (endpointCallState s) t) :
    t.mem.readSize .q s.regs.rsp = continuation s := by
  apply read_word_unchanged
  intro i hi
  apply endpoint_result_outside entry run
  intro stackHit
  have member : returnSlot s ∈ readRegions s := by simp [readRegions]
  have ne : returnSlot s ≠ stack s := by
    intro eq
    have h := congrArg Region.size eq
    change 8 = 192 at h
    omega
  apply entry.stackSeparate (returnSlot s) (List.mem_append_left _ member) ne _ stackHit
  exact Discv5.Bucket.X86_64.offset_in (entry.readValid _ member) hi

theorem returned_stack (s t : Cpu) (run : Discv5.ENREndpoint.X86_64.Run (endpointCallState s) t) :
    t.regs.rsp = s.regs.rsp - 88#64 := by
  rw [run.2.2.2.1, (endpoint_call_registers s).2.2.1]
  have h : 96#64 = 88#64 + 8#64 := by decide
  rw [h, ← BitVec.sub_sub, BitVec.sub_add_cancel]

def releaseFrame (s : Cpu) (pc : Address) : Cpu :=
  {s with
    regs := s.regs.set .rsp (s.regs.rsp + 40#64)
    flags := Flags.add .q s.regs.rsp 40 s.flags
    rip := pc}

theorem release_frame {g : Grants} {initial s : Cpu} (entry : Entry g initial enr)
    (start : Cursor initial ⟨109, by decide⟩ s) :
    Replay initial.rip (continuation initial) s [event initial.rip ⟨109, by decide⟩]
      (releaseFrame s (sitePC initial.rip ⟨110, by decide⟩)) ∧
    Cursor initial ⟨110, by decide⟩ (releaseFrame s (sitePC initial.rip ⟨110, by decide⟩)) := by
  have effect : step (instructionAt ⟨109, by decide⟩) s = releaseFrame s (sitePC initial.rip ⟨110, by decide⟩) := by
    change step ⟨.bin .add .q (.reg .rsp) (.imm 40), 4⟩ s = _
    rw [Discv5.Bucket.X86_64.immediate_add _ _ _ _ start.live, start.pc,
      site_add _ ⟨109, by decide⟩ ⟨110, by decide⟩ 4#64 (by decide +kernel)]
    simp [releaseFrame, Cpu.setRip, Cpu.setReg, Cpu.setFlags, Regs.get, Value.writeView_q]
  have obs : observe s (instructionAt ⟨109, by decide⟩) = event initial.rip ⟨109, by decide⟩ := by
    change (⟨s.rip, 4, none, none⟩ : Access) = ⟨sitePC initial.rip ⟨109, by decide⟩, 4, none, none⟩
    rw [start.pc]
  exact ⟨start.instruction entry effect obs, ⟨rfl, start.live, start.image⟩⟩

end Discv5.NodeAdd.X86_64
