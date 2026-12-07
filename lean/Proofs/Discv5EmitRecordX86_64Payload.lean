import Proofs.Discv5EmitRecordX86_64Prepare

namespace Discv5.EmitRecord.X86_64

open X86 Discv5.Baseline
open Discv5.Bucket.X86_64 (offset_in spillAddress spill_one_less)

set_option maxRecDepth 6500
set_option maxHeartbeats 850000

def tested (s v : Cpu) : Cpu :=
  {v with
    flags := Flags.logic .q v.regs.rax (v.oracle.bits v.oracle.cursor) v.flags
    oracle := {v.oracle with cursor := v.oracle.cursor + 1}
    rip := sitePC s.rip 15}

def rejectState (s v : Cpu) : Cpu := (tested s v).setRip (copyResume s.rip)
def lengthInput (s v : Cpu) : Cpu := (tested s v).setRip (sitePC s.rip 16)

def lengthStore (s v : Cpu) : Cpu :=
  {lengthInput s v with
    mem := v.mem.writeSize .q (v.regs.rax + 16#64) v.regs.rbp
    rip := sitePC s.rip 17}

def copyArguments (s v : Cpu) : Cpu :=
  let a := registerAt (lengthStore s v) .rdi (v.regs.rax + 24#64) (sitePC s.rip 18)
  let b := registerAt a .rsi (v.regs.rbx + 192#64) (sitePC s.rip 19)
  registerAt b .rdx v.regs.rbp (sitePC s.rip 20)

def copyEntryState (s v : Cpu) : Cpu :=
  let a := copyArguments s v
  {a with
    regs := a.regs.set .rsp (spillAddress s 8)
    mem := a.mem.writeSize .q (spillAddress s 8) (copyResume s.rip)
    rip := copyPC s.rip}

def payloadTrace (s v : Cpu) : List Access :=
  [plain s 14, plain s 15, writeAccess s 16 (v.regs.rax + 16#64), plain s 17, plain s 18, plain s 19,
    writeAccess s 20 (spillAddress s 8)]

theorem site_canonical {g : Grants} {actual : Nat} {s : Cpu} (entry : Entry g actual s) (i : Site) :
    canonical (sitePC s.rip i) = true := by
  have fits := (by decide +kernel : ∀ i : Site, offsets[i]! < 89) i
  have inside := offset_in (entry.codeValid (callerCode s) (by simp [imageRegions])) fits
  exact (entry.codeGrant (callerCode s) (by simp [imageRegions]) _ inside).2

theorem test_output {g : Grants} {actual : Nat} {s v : Cpu} (entry : Entry g actual s)
    (frame : AuthorityFrame s v.mem) (live : v.ms = none) (pc : v.rip = actionResume s.rip) :
    Replay s.rip (continuation s) v [plain s 14] (tested s v) := by
  apply run_site entry frame 14 live pc
  · change step ⟨.bin .test .q (.reg .rax) (.reg .rax), 3⟩ v = _
    rw [step_test_reg_reg .q .rax .rax live, pc]
    simp only [tested, Cpu.getReg, Regs.get, Bool.false_eq_true, if_false, Value.trunc_q, BitVec.and_self]
    rw [show actionResume s.rip + 3#64 = sitePC s.rip 15 from adjacent _ 14 15 3 rfl]
  · change (⟨v.rip, 3, none, none⟩ : Access) = _
    rw [pc]
    rfl

theorem branch_result {g : Grants} {actual : Nat} {s v : Cpu} (entry : Entry g actual s)
    (frame : AuthorityFrame s v.mem) (live : v.ms = none) (taken : Bool)
    (check : (v.regs.rax == 0#64) = taken) :
    Replay s.rip (continuation s) (tested s v) [plain s 15]
      (if taken then rejectState s v else lengthInput s v) := by
  have next : sitePC s.rip 15 + 2#64 + 23#64 = copyResume s.rip := by
    unfold sitePC copyResume
    rw [BitVec.add_assoc, BitVec.add_assoc]
    rfl
  have condition : Cc.e.eval (tested s v).flags = taken := by
    change Value.isZero .q v.regs.rax = taken
    simpa only [Value.isZero, Value.trunc_q] using check
  apply run_site (u := tested s v) entry frame 15 live rfl
  · change step ⟨.jcc .e 23, 2⟩ (tested s v) = _
    have canon : canonical ((tested s v).rip + 2#64 + 23#64) = true := by
      change canonical (sitePC s.rip 15 + 2#64 + 23#64) = true
      rw [next]
      exact site_canonical entry 21
    rw [step_jcc (s := tested s v) (len := 2) .e 23 live (fun _ => canon), condition]
    cases taken
    · change (tested s v).setRip (sitePC s.rip 15 + 2#64) = _
      rw [adjacent _ 15 16 2 rfl]
      rfl
    · change (tested s v).setRip (sitePC s.rip 15 + 2#64 + 23#64) = _
      rw [next]
      rfl
  · rfl

theorem reject_branch {g : Grants} {actual : Nat} {s v : Cpu} (entry : Entry g actual s)
    (frame : AuthorityFrame s v.mem) (live : v.ms = none) (pc : v.rip = actionResume s.rip)
    (zero : v.regs.rax = 0#64) :
    Replay s.rip (continuation s) v [plain s 14, plain s 15] (rejectState s v) :=
  (test_output entry frame live pc).append (branch_result entry frame live true (by rw [zero]; rfl))

theorem payload {g : Grants} {actual : Nat} {s v : Cpu} (entry : Entry g actual s)
    (frame : AuthorityFrame s v.mem) (written : AuthorityFrame s (lengthStore s v).mem)
    (live : v.ms = none) (pc : v.rip = actionResume s.rip) (st : v.regs.rsp = spillAddress s 7)
    (nonzero : v.regs.rax ≠ 0#64) :
    Replay s.rip (continuation s) v (payloadTrace s v) (copyEntryState s v) := by
  let a := lengthInput s v
  let b := lengthStore s v
  let c := registerAt b .rdi (v.regs.rax + 24#64) (sitePC s.rip 18)
  let d := registerAt c .rsi (v.regs.rbx + 192#64) (sitePC s.rip 19)
  have first := test_output entry frame live pc
  have second := branch_result entry frame live false (beq_eq_false_iff_ne.mpr nonzero)
  let target : Ea := {base := some .rax, disp := 16}
  have third : Replay s.rip (continuation s) a [writeAccess s 16 (v.regs.rax + 16#64)] b := by
    apply run_site (u := a) entry frame 16 live rfl
    · change step ⟨.mov .q (.mem target) (.reg .rbp), 4⟩ a = b
      rw [step_mov_mem_reg (s := a) (len := 4) .q target .rbp live rfl]
      have address : target.addr a (sitePC s.rip 16 + 4#64) = v.regs.rax + 16#64 := by
        simp [target, Ea.addr, Ea.offset, a, lengthInput, tested] <;> rfl
      rw [show a.rip = sitePC s.rip 16 from rfl, address, show a.getReg .q .rbp = v.regs.rbp from by
        simp only [Cpu.getReg, Bool.false_eq_true, if_false, Value.trunc_q]
        rfl]
      change {a with
        mem := v.mem.writeSize .q (v.regs.rax + 16#64) v.regs.rbp
        rip := sitePC s.rip 16 + 4#64} = b
      rw [adjacent _ 16 17 4 rfl]
      rfl
    · change (⟨sitePC s.rip 16, 4, none, some (target.addr a (sitePC s.rip 16 + 4#64), 8)⟩ : Access) = _
      have address : target.addr a (sitePC s.rip 16 + 4#64) = v.regs.rax + 16#64 := by
        simp [target, Ea.addr, Ea.offset, a, lengthInput, tested] <;> rfl
      rw [address]
      rfl
  let dst : Ea := {base := some .rax, disp := 24}
  have fourth : Replay s.rip (continuation s) b [plain s 17] c := by
    apply run_site (u := b) entry written 17 live rfl
    · change step ⟨.lea .q .rdi dst, 4⟩ b = c
      rw [step_lea (s := b) (len := 4) .q .rdi dst live rfl]
      have address : dst.offset b (sitePC s.rip 17 + 4#64) = v.regs.rax + 24#64 := by
        simp [dst, Ea.offset, b, lengthStore, lengthInput, tested] <;> rfl
      rw [show b.rip = sitePC s.rip 17 from rfl, address]
      change registerAt b .rdi (v.regs.rax + 24#64) (sitePC s.rip 17 + 4#64) = c
      rw [adjacent _ 17 18 4 rfl]
    · rfl
  have fifth : Replay s.rip (continuation s) c [plain s 18] d := by
    apply run_site (u := c) entry written 18 live rfl
    · change step ⟨.lea .q .rsi {base := some .rbx, disp := 192}, 7⟩ c = d
      rw [step_lea (s := c) (len := 7) .q .rsi ({base := some .rbx, disp := 192} : Ea) live rfl]
      have addr : ({base := some .rbx, disp := 192} : Ea).offset c (sitePC s.rip 18 + 7#64) =
          v.regs.rbx + 192#64 := by simp [Ea.offset, c, registerAt, b, lengthStore, lengthInput, tested] <;> rfl
      rw [show c.rip = sitePC s.rip 18 from rfl, addr]
      change registerAt c .rsi (v.regs.rbx + 192#64) (sitePC s.rip 18 + 7#64) = d
      rw [adjacent _ 18 19 7 rfl]
    · rfl
  have sixth := register_move (u := d) entry written 19 20 live rfl .rdx .rbp 3 rfl rfl
  have copyStart : canonical (copyPC s.rip) = true := by
    have h := offset_in (entry.codeValid (copyCode s) (by simp [imageRegions])) (by decide : 0 < 9)
    have inside : (copyCode s).Contains (copyPC s.rip) := by
      change (copyCode s).Contains ((copyCode s).base + 0#64) at h
      simpa only [BitVec.add_zero] using h
    exact (entry.codeGrant (copyCode s) (by simp [imageRegions]) _ inside).2
  have call : step instructions[20]! (copyArguments s v) = copyEntryState s v := by
    have goalPC : (copyArguments s v).rip + 5#64 + (-10170#64) = copyPC s.rip := copy_target s.rip
    change step ⟨.call (.rel (-10170#64)), 5⟩ (copyArguments s v) = _
    refine (step_call_rel (s := copyArguments s v) (len := 5) (-10170#64) live (goalPC.symm ▸ copyStart)).trans ?_
    have addr : (copyArguments s v).regs.rsp = spillAddress s 7 := st
    change { copyArguments s v with
      mem := (copyArguments s v).mem.writeSize .q ((copyArguments s v).regs.rsp - 8#64) ((copyArguments s v).rip + 5#64)
      regs := (copyArguments s v).regs.set .rsp ((copyArguments s v).regs.rsp - 8#64)
      rip := (copyArguments s v).rip + 5#64 + (-10170#64) } = _
    have advance : (copyArguments s v).rip + 5#64 = copyResume s.rip := adjacent _ 20 21 5 rfl
    rw [goalPC, advance, addr, spill_one_less]
    rfl
  have seventh := run_site (u := copyArguments s v) entry written 20 live rfl (writeAccess s 20 (spillAddress s 8)) call (by
    change (⟨sitePC s.rip 20, 5, none, some (v.regs.rsp - 8#64, 8)⟩ : Access) = _
    rw [st, spill_one_less]
    rfl)
  exact first.append (second.append (third.append (fourth.append (fifth.append (sixth.append seventh)))))

end Discv5.EmitRecord.X86_64
