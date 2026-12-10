import Proofs.Discv5ShellSendX86_64LinuxPops

namespace Discv5.ShellSend.X86_64.Linux

open X86 Discv5.Baseline
open Discv5.Zero.X86_64 (Grants)
open Discv5.Bucket.X86_64 (spillAddress spillRegister immediate_add read_word_unchanged read_write_word writeN_outside)
open Discv5.ShellSockaddr.X86_64 (shift_span)

set_option maxRecDepth 4000
set_option maxHeartbeats 2000000
set_option linter.unusedSimpArgs false

def storeError (s v : Cpu) : Cpu :=
  {v with
    mem := v.mem.writeSize .q (s.regs.rdx + 16) v.regs.r13
    rip := v.rip + 5}

def zeroStatus (v : Cpu) : Cpu :=
  {v with
    regs := {v.regs with rax := 0}
    flags := Flags.logic .d 0 (v.oracle.bits v.oracle.cursor) v.flags
    oracle := {v.oracle with cursor := v.oracle.cursor + 1}
    rip := v.rip + 2}

def deallocate (s v : Cpu) : Cpu :=
  let u := zeroStatus v
  {u with
    regs := {u.regs with rsp := spillAddress s 6}
    flags := Flags.add .q u.regs.rsp 136 u.flags
    rip := u.rip + 7}

theorem write_error_step {g : Grants} {table socket action s v} (e : Entry g table socket action s)
    (c : SendCompletion) (prep : Prepared s v) (saved : Saved s v)
    (pc : v.rip = pcAt s.rip ⟨36, by decide⟩) :
    (∃ trace, Replay c s.rip (continuation s) v trace [] (storeError s v) ∧ trace.length = 1 ∧ trace = storeErrorTrace s) ∧
    Prepared s (storeError s v) ∧ Saved s (storeError s v) ∧
    (storeError s v).rip = pcAt s.rip ⟨37, by decide⟩ := by
  let ea : Ea := {base := some .r12, disp := 16}
  have r12 : v.regs.get .r12 = s.regs.rdx := prep.event
  have addr : ea.addr v (v.rip + 5#64) = s.regs.rdx + 16#64 := by
    simp [ea, Ea.addr, Ea.offset, r12]
  have exec : step ⟨.mov .q (.mem ea) (.reg .r13), 5⟩ v = storeError s v := by
    rw [step_mov_mem_reg .q ea .r13 prep.live rfl, addr]
    simp [storeError, Cpu.getReg, Regs.get, Value.trunc_q]
  have run := userStep e c ⟨36, by decide⟩ ⟨.mov .q (.mem ea) (.reg .r13), 5⟩ rfl prep.live prep.frame pc exec
  refine ⟨⟨_, run, rfl, ?_⟩, ⟨prep.live, ?_, prep.stack, prep.context, prep.action, prep.event⟩,
    event_word_saved e saved _, ?_⟩
  · simp only [observe, addr]
    simp [storeErrorTrace, ordinaryAt, pc, pcAt, linuxOffsets]
  · apply write_word_frame prep.frame
    intro i hi
    exact .inr (shift_span (r := eventRegion s) (e.regionsValid _ (by simp))
      (by change 16 + 8 ≤ 24; decide) i hi)
  · unfold storeError
    rw [pc]
    change s.rip + 135#64 + 5#64 = s.rip + 140#64
    rw [BitVec.add_assoc]
    rfl

theorem tail_step {g : Grants} {table socket action s v} (e : Entry g table socket action s)
    (c : SendCompletion) (prep : Prepared s v) (pc : v.rip = pcAt s.rip ⟨37, by decide⟩) :
    ∃ trace, Replay c s.rip (continuation s) v trace [] (deallocate s v) ∧ trace.length = 2 ∧ trace = afterStatusTrace s := by
  have zero : step ⟨.bin .xor .d (.reg .rax) (.reg .rax), 2⟩ v = zeroStatus v := by
    rw [step_xor_reg_reg .d .rax .rax prep.live]
    simp [zeroStatus, Regs.set, Value.writeView, Value.trunc, Size.mask]
  have live : (zeroStatus v).ms = none := prep.live
  have stack : (zeroStatus v).regs.get .rsp = sockaddrAddress s := prep.stack
  have restored : sockaddrAddress s + 136 = spillAddress s 6 := by
    unfold sockaddrAddress spillAddress
    change s.regs.rsp - 184#64 + 136#64 = s.regs.rsp - 48#64
    rw [BitVec.sub_eq_add_neg, BitVec.sub_eq_add_neg, BitVec.add_assoc]
    rfl
  have free : step ⟨.bin .add .q (.reg .rsp) (.imm 136), 7⟩ (zeroStatus v) = deallocate s v := by
    rw [immediate_add _ _ _ _ live, stack, restored]
    have addr : (zeroStatus v).regs.rsp = sockaddrAddress s := stack
    simp [deallocate, Cpu.setReg, Cpu.setFlags, Cpu.setRip, Regs.set, Value.writeView_q, addr]
  have atFree : (zeroStatus v).rip = pcAt s.rip ⟨38, by decide⟩ := by
    unfold zeroStatus
    rw [pc]
    change s.rip + 140#64 + 2#64 = s.rip + 142#64
    rw [BitVec.add_assoc]
    rfl
  have a := userStep e c ⟨37, by decide⟩ _ rfl prep.live prep.frame pc zero
  have b := userStep e c ⟨38, by decide⟩ _ rfl live prep.frame atFree free
  refine ⟨_, a.append b, rfl, ?_⟩
  simp [afterStatusTrace, plain, ordinaryAt, observe, pc, atFree, pcAt, linuxOffsets]

structure Returned (s t : Cpu) : Prop where
  live : t.ms = none
  frame : Frame s t
  result : t.regs.rax = 0
  rip : t.rip = continuation s
  stack : t.regs.rsp = s.regs.rsp + 8
  registers : ∀ i < 6, t.regs.get (spillRegister i) = s.regs.get (spillRegister i)

theorem epilogue {g : Grants} {table socket action s v} (e : Entry g table socket action s)
    (c : SendCompletion) (prep : Prepared s v) (saved : Saved s v)
    (pc : v.rip = pcAt s.rip ⟨37, by decide⟩) :
    ∃ trace t, Replay c s.rip (continuation s) v trace [] t ∧
      trace.length = 9 ∧ trace = tailTrace s ∧ t.mem = v.mem ∧ Returned s t := by
  obtain ⟨a, head, length, headEq⟩ := tail_step e c prep pc
  let u := deallocate s v
  have uPC : u.rip = pcAt s.rip ⟨39, by decide⟩ := by
    change v.rip + 2#64 + 7#64 = pcAt s.rip ⟨39, by decide⟩
    rw [pc]
    change s.rip + 140#64 + 2#64 + 7#64 = s.rip + 149#64
    rw [BitVec.add_assoc, BitVec.add_assoc]
    rfl
  have uSP : u.regs.rsp = spillAddress s 6 := rfl
  have uLive : u.ms = none := prep.live
  have uFrame : Frame s u := prep.frame
  have properties := pop_properties s u uPC uSP uLive 6 (by decide)
  have pops := pop_replay e c uPC uSP uLive uFrame 6 (by decide)
  have ret := return_replay e c uPC uSP uLive uFrame
  refine ⟨_, returned s u, head.append (pops.append ret), ?_, ?_, ?_, ?_⟩
  · simp [length, popTrace_length]
  · have ps := pop_trace_expected s u uPC uSP uLive 6 (by decide)
    have never := properties.2.2
    simp only [tailTrace, headEq, ps, List.append_assoc]
    rw [return_trace_expected _ _ never.1 never.2]
  · exact properties.2.1
  · have frame : Frame s (returned s u) := by
      intro x h
      change (popState u 6).mem.read x = s.mem.read x
      rw [properties.2.1]
      exact uFrame x h
    have rax : (returned s u).regs.rax = 0 := pops_rax s u uPC uSP uLive 6 (by decide)
    exact ⟨properties.1, frame, rax, rfl, rfl,
      fun k fit => returned_saved s u uPC uSP uLive saved k fit⟩

theorem write_error_field {g : Grants} {table socket action s v}
    (e : Entry g table socket action s) {size kind error : UInt64}
    (current : encodeEvent s v ⟨size, kind, error⟩) :
    encodeEvent s (storeError s v) ⟨size, kind, UInt64.ofBitVec v.regs.r13⟩ := by
  have span := e.regionsValid (eventRegion s) (by simp)
  have byteNat (n i : Nat) (fit : n+i < 24) :
      (s.regs.rdx + BitVec.ofNat 64 n + BitVec.ofNat 64 i).toNat = s.regs.rdx.toNat + n + i := by
    change s.regs.rdx.toNat + 24 ≤ 2^64 at span
    rw [BitVec.add_assoc, ← BitVec.ofNat_add, BitVec.toNat_add, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (show n+i < 2^64 by omega), Nat.mod_eq_of_lt (by omega)]
    omega
  have preserve (n : Nat) (fit : n+8 ≤ 16) :
      (storeError s v).mem.readSize .q (s.regs.rdx + BitVec.ofNat 64 n) =
        v.mem.readSize .q (s.regs.rdx + BitVec.ofNat 64 n) := by
    apply read_word_unchanged
    intro i hi
    apply writeN_outside
    intro j hj same
    change j < 8 at hj
    have h := congrArg BitVec.toNat same
    change (s.regs.rdx + BitVec.ofNat 64 n + BitVec.ofNat 64 i).toNat =
      (s.regs.rdx + BitVec.ofNat 64 16 + BitVec.ofNat 64 j).toNat at h
    rw [byteNat n i (by omega), byteNat 16 j (by omega)] at h
    omega
  have sizeSame : (storeError s v).mem.readSize .q s.regs.rdx = v.mem.readSize .q s.regs.rdx := by
    simpa using preserve 0 (by decide)
  exact ⟨sizeSame.trans current.1, (preserve 8 (by decide)).trans current.2.1, read_write_word _ _ _⟩

end Discv5.ShellSend.X86_64.Linux
