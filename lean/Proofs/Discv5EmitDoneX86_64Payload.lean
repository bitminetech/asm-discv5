import Proofs.Discv5EmitDoneX86_64Prepare

namespace Discv5.EmitDone.X86_64

open X86 Discv5.Baseline
open Discv5.Bucket.X86_64 (offset_in spillAddress spill_one_less)

set_option maxRecDepth 6500
set_option maxHeartbeats 850000

def tested (s v : Cpu) : Cpu :=
  {v with
    flags := Flags.logic .q v.regs.rax (v.oracle.bits v.oracle.cursor) v.flags
    oracle := {v.oracle with cursor := v.oracle.cursor + 1}
    rip := sitePC s.rip 14}

def rejectState (s v : Cpu) : Cpu := (tested s v).setRip (copyResume s.rip)
def foundInput (s v : Cpu) : Cpu := (tested s v).setRip (sitePC s.rip 15)

def foundStore (s v : Cpu) : Cpu :=
  {foundInput s v with
    mem := v.mem.writeSize .q (v.regs.rax + 48#64) v.regs.rbp
    rip := sitePC s.rip 16}

def copyArguments (s v : Cpu) : Cpu :=
  let a := registerAt (foundStore s v) .rdi (v.regs.rax + 16#64) (sitePC s.rip 17)
  let b := registerAt a .rsi v.regs.rbx (sitePC s.rip 18)
  registerAt b .rdx 32 (sitePC s.rip 19)

def copyEntryState (s v : Cpu) : Cpu :=
  let a := copyArguments s v
  {a with
    regs := a.regs.set .rsp (spillAddress s 8)
    mem := a.mem.writeSize .q (spillAddress s 8) (copyResume s.rip)
    rip := copyPC s.rip}

def payloadTrace (s v : Cpu) : List Access :=
  [plain s 13, plain s 14, writeAccess s 15 (v.regs.rax + 48#64), plain s 16, plain s 17, plain s 18,
    writeAccess s 19 (spillAddress s 8)]

theorem site_canonical {g : Grants} {actual : Nat} {s : Cpu} (entry : Entry g actual s) (i : Site) :
    canonical (sitePC s.rip i) = true := by
  have fits := (by decide +kernel : ∀ i : Site, offsets[i]! < 79) i
  have inside := offset_in (entry.codeValid (callerCode s) (by simp [imageRegions])) fits
  exact (entry.codeGrant (callerCode s) (by simp [imageRegions]) _ inside).2

theorem test_output {g : Grants} {actual : Nat} {s v : Cpu} (entry : Entry g actual s)
    (frame : AuthorityFrame s v.mem) (live : v.ms = none) (pc : v.rip = actionResume s.rip) :
    Replay s.rip (continuation s) v [plain s 13] (tested s v) := by
  apply run_site entry frame 13 live pc
  · change step ⟨.bin .test .q (.reg .rax) (.reg .rax), 3⟩ v = _
    rw [step_test_reg_reg .q .rax .rax live, pc]
    simp only [tested, Cpu.getReg, Regs.get, Bool.false_eq_true, if_false, Value.trunc_q, BitVec.and_self]
    rw [show actionResume s.rip + 3#64 = sitePC s.rip 14 from adjacent _ 13 14 3 rfl]
  · change (⟨v.rip, 3, none, none⟩ : Access) = _
    rw [pc]
    rfl

theorem branch_result {g : Grants} {actual : Nat} {s v : Cpu} (entry : Entry g actual s)
    (frame : AuthorityFrame s v.mem) (live : v.ms = none) (taken : Bool)
    (check : (v.regs.rax == 0#64) = taken) :
    Replay s.rip (continuation s) (tested s v) [plain s 14]
      (if taken then rejectState s v else foundInput s v) := by
  have next : sitePC s.rip 14 + 2#64 + 21#64 = copyResume s.rip := by
    unfold sitePC copyResume
    rw [BitVec.add_assoc, BitVec.add_assoc]
    rfl
  have condition : Cc.e.eval (tested s v).flags = taken := by
    change Value.isZero .q v.regs.rax = taken
    simpa only [Value.isZero, Value.trunc_q] using check
  apply run_site (u := tested s v) entry frame 14 live rfl
  · change step ⟨.jcc .e 21, 2⟩ (tested s v) = _
    have canon : canonical ((tested s v).rip + 2#64 + 21#64) = true := by
      change canonical (sitePC s.rip 14 + 2#64 + 21#64) = true
      rw [next]
      exact site_canonical entry 20
    rw [step_jcc (s := tested s v) (len := 2) .e 21 live (fun _ => canon), condition]
    cases taken
    · change (tested s v).setRip (sitePC s.rip 14 + 2#64) = _
      rw [adjacent _ 14 15 2 rfl]
      rfl
    · change (tested s v).setRip (sitePC s.rip 14 + 2#64 + 21#64) = _
      rw [next]
      rfl
  · rfl

theorem reject_branch {g : Grants} {actual : Nat} {s v : Cpu} (entry : Entry g actual s)
    (frame : AuthorityFrame s v.mem) (live : v.ms = none) (pc : v.rip = actionResume s.rip)
    (zero : v.regs.rax = 0#64) :
    Replay s.rip (continuation s) v [plain s 13, plain s 14] (rejectState s v) :=
  (test_output entry frame live pc).append (branch_result entry frame live true (by rw [zero]; rfl))

theorem payload {g : Grants} {actual : Nat} {s v : Cpu} (entry : Entry g actual s)
    (frame : AuthorityFrame s v.mem) (written : AuthorityFrame s (foundStore s v).mem)
    (live : v.ms = none) (pc : v.rip = actionResume s.rip) (st : v.regs.rsp = spillAddress s 7)
    (nonzero : v.regs.rax ≠ 0#64) :
    Replay s.rip (continuation s) v (payloadTrace s v) (copyEntryState s v) := by
  let a := foundInput s v
  let b := foundStore s v
  let c := registerAt b .rdi (v.regs.rax + 16#64) (sitePC s.rip 17)
  let d := registerAt c .rsi v.regs.rbx (sitePC s.rip 18)
  have first := test_output entry frame live pc
  have second := branch_result entry frame live false (beq_eq_false_iff_ne.mpr nonzero)
  let target : Ea := {base := some .rax, disp := 48}
  have third : Replay s.rip (continuation s) a [writeAccess s 15 (v.regs.rax + 48#64)] b := by
    apply run_site (u := a) entry frame 15 live rfl
    · change step ⟨.mov .q (.mem target) (.reg .rbp), 4⟩ a = b
      rw [step_mov_mem_reg (s := a) (len := 4) .q target .rbp live rfl]
      have address : target.addr a (sitePC s.rip 15 + 4#64) = v.regs.rax + 48#64 := by
        simp [target, Ea.addr, Ea.offset, a, foundInput, tested] <;> rfl
      rw [show a.rip = sitePC s.rip 15 from rfl, address, show a.getReg .q .rbp = v.regs.rbp from by
        simp only [Cpu.getReg, Bool.false_eq_true, if_false, Value.trunc_q]
        rfl]
      change {a with
        mem := v.mem.writeSize .q (v.regs.rax + 48#64) v.regs.rbp
        rip := sitePC s.rip 15 + 4#64} = b
      rw [adjacent _ 15 16 4 rfl]
      rfl
    · change (⟨sitePC s.rip 15, 4, none, some (target.addr a (sitePC s.rip 15 + 4#64), 8)⟩ : Access) = _
      have address : target.addr a (sitePC s.rip 15 + 4#64) = v.regs.rax + 48#64 := by
        simp [target, Ea.addr, Ea.offset, a, foundInput, tested] <;> rfl
      rw [address]
      rfl
  let dst : Ea := {base := some .rax, disp := 16}
  have fourth : Replay s.rip (continuation s) b [plain s 16] c := by
    apply run_site (u := b) entry written 16 live rfl
    · change step ⟨.lea .q .rdi dst, 4⟩ b = c
      rw [step_lea (s := b) (len := 4) .q .rdi dst live rfl]
      have address : dst.offset b (sitePC s.rip 16 + 4#64) = v.regs.rax + 16#64 := by
        simp [dst, Ea.offset, b, foundStore, foundInput, tested] <;> rfl
      rw [show b.rip = sitePC s.rip 16 from rfl, address]
      change registerAt b .rdi (v.regs.rax + 16#64) (sitePC s.rip 16 + 4#64) = c
      rw [adjacent _ 16 17 4 rfl]
    · rfl
  have fifth := register_move (u := c) entry written 17 18 live rfl .rsi .rbx 3 rfl rfl
  have sixth := immediate_move (u := d) entry written 18 19 live rfl .rdx 32 5 rfl rfl rfl
  have copyStart : canonical (copyPC s.rip) = true := by
    have h := offset_in (entry.codeValid (copyCode s) (by simp [imageRegions])) (by decide : 0 < 9)
    have inside : (copyCode s).Contains (copyPC s.rip) := by
      change (copyCode s).Contains ((copyCode s).base + 0#64) at h
      simpa only [BitVec.add_zero] using h
    exact (entry.codeGrant (copyCode s) (by simp [imageRegions]) _ inside).2
  have call : step instructions[19]! (copyArguments s v) = copyEntryState s v := by
    have goalPC : (copyArguments s v).rip + 5#64 + (-10384#64) = copyPC s.rip := copy_target s.rip
    change step ⟨.call (.rel (-10384#64)), 5⟩ (copyArguments s v) = _
    refine (step_call_rel (s := copyArguments s v) (len := 5) (-10384#64) live (goalPC.symm ▸ copyStart)).trans ?_
    have addr : (copyArguments s v).regs.rsp = spillAddress s 7 := st
    change { copyArguments s v with
      mem := (copyArguments s v).mem.writeSize .q ((copyArguments s v).regs.rsp - 8#64) ((copyArguments s v).rip + 5#64)
      regs := (copyArguments s v).regs.set .rsp ((copyArguments s v).regs.rsp - 8#64)
      rip := (copyArguments s v).rip + 5#64 + (-10384#64) } = _
    have advance : (copyArguments s v).rip + 5#64 = copyResume s.rip := adjacent _ 19 20 5 rfl
    rw [goalPC, advance, addr, spill_one_less]
    rfl
  have seventh := run_site (u := copyArguments s v) entry written 19 live rfl (writeAccess s 19 (spillAddress s 8)) call (by
    change (⟨sitePC s.rip 19, 5, none, some (v.regs.rsp - 8#64, 8)⟩ : Access) = _
    rw [st, spill_one_less]
    rfl)
  exact first.append (second.append (third.append (fourth.append (fifth.append (sixth.append seventh)))))

end Discv5.EmitDone.X86_64
