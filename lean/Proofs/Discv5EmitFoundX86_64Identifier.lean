import Proofs.Discv5EmitFoundX86_64Branch

namespace Discv5.EmitFound.X86_64
open X86 Discv5.Baseline
open Discv5.Bucket.X86_64 (offset_in spillAddress spill_one_less)
attribute [local irreducible] byteList
set_option linter.unusedSimpArgs false
set_option maxRecDepth 8000
set_option maxHeartbeats 3000000

def outputSaved (s v : Cpu) : Cpu := registerAt (lengthInput s v) .r12 v.regs.rax (sitePC s.rip 17)
def lengthStore (s v : Cpu) : Cpu :=
  {outputSaved s v with
    mem := v.mem.writeSize .q (v.regs.rax + 48#64) v.regs.rbp
    rip := sitePC s.rip 18}
def idArguments (s v : Cpu) : Cpu :=
  let a := registerAt (lengthStore s v) .rdi (v.regs.rax + 16#64) (sitePC s.rip 19)
  let b := registerAt a .rsi (v.regs.r15 + 2264#64) (sitePC s.rip 20)
  registerAt b .rdx 32 (sitePC s.rip 21)
def idEntryState (s v : Cpu) : Cpu :=
  let a := idArguments s v
  {a with
    regs := a.regs.set .rsp (spillAddress s 8)
    mem := a.mem.writeSize .q (spillAddress s 8) (idResume s.rip)
    rip := copyPC s.rip}
def identifierTrace (s v : Cpu) : List Access :=
  [plain s 14, plain s 15, plain s 16, writeAccess s 17 (v.regs.rax + 48#64),
    plain s 18, plain s 19, plain s 20, writeAccess s 21 (spillAddress s 8)]

theorem prepare_identifier {g : Grants} {actual : Nat} {s v : Cpu} (entry : Entry g actual s)
    (frame : AuthorityFrame s v.mem) (written : AuthorityFrame s (lengthStore s v).mem)
    (live : v.ms = none) (pc : v.rip = actionResume s.rip) (st : v.regs.rsp = spillAddress s 7)
    (nonzero : v.regs.rax ≠ 0#64) :
    Replay s.rip (continuation s) v (identifierTrace s v) (idEntryState s v) := by
  let a := lengthInput s v
  let b := outputSaved s v
  let c := lengthStore s v
  let d := registerAt c .rdi (v.regs.rax + 16#64) (sitePC s.rip 19)
  let e := registerAt d .rsi (v.regs.r15 + 2264#64) (sitePC s.rip 20)
  have first := test_output entry frame live pc
  have second := branch_result entry frame live false (beq_eq_false_iff_ne.mpr nonzero)
  have third := register_move (u := a) entry frame 16 17 live rfl .r12 .rax 3 rfl rfl
  let target : Ea := {base := some .r12, disp := 48}
  have fourth : Replay s.rip (continuation s) b [writeAccess s 17 (v.regs.rax + 48#64)] c := by
    apply run_site (u := b) entry frame 17 live rfl
    · change step ⟨.mov .q (.mem target) (.reg .rbp), 5⟩ b = c
      rw [step_mov_mem_reg (s := b) (len := 5) .q target .rbp live rfl]
      have address : target.addr b (sitePC s.rip 17 + 5#64) = v.regs.rax + 48#64 := by
        simp [target, Ea.addr, Ea.offset, b, outputSaved, registerAt, a, lengthInput, tested, Regs.get, Regs.set]
      rw [show b.rip = sitePC s.rip 17 from rfl, address,
        show b.getReg .q .rbp = v.regs.rbp from by
          simp [Cpu.getReg, b, outputSaved, registerAt, a, lengthInput, tested, Regs.get, Regs.set]]
      change {b with
        mem := v.mem.writeSize .q (v.regs.rax + 48#64) v.regs.rbp
        rip := sitePC s.rip 17 + 5#64} = c
      rw [adjacent _ 17 18 5 rfl]
      rfl
    · change (⟨sitePC s.rip 17, 5, none, some (target.addr b (sitePC s.rip 17 + 5#64), 8)⟩ : Access) = _
      simp [target, Ea.addr, Ea.offset, b, outputSaved, registerAt, a, lengthInput, tested,
        Regs.get, Regs.set, writeAccess, plain]
      rfl
  let dst : Ea := {base := some .r12, disp := 16}
  have fifth : Replay s.rip (continuation s) c [plain s 18] d := by
    apply run_site (u := c) entry written 18 live rfl
    · change step ⟨.lea .q .rdi dst, 5⟩ c = d
      rw [step_lea (s := c) (len := 5) .q .rdi dst live rfl]
      have address : dst.offset c (sitePC s.rip 18 + 5#64) = v.regs.rax + 16#64 := by
        simp [dst, Ea.offset, c, lengthStore, b, outputSaved, registerAt, a, lengthInput, tested, Regs.get, Regs.set]
      rw [show c.rip = sitePC s.rip 18 from rfl, address]
      change registerAt c .rdi (v.regs.rax + 16#64) (sitePC s.rip 18 + 5#64) = d
      rw [adjacent _ 18 19 5 rfl]
    · rfl
  have sixth : Replay s.rip (continuation s) d [plain s 19] e := by
    apply run_site (u := d) entry written 19 live rfl
    · change step ⟨.lea .q .rsi {base := some .r15, disp := 2264}, 7⟩ d = e
      rw [step_lea (s := d) (len := 7) .q .rsi ({base := some .r15, disp := 2264} : Ea) live rfl]
      have addr : ({base := some .r15, disp := 2264} : Ea).offset d (sitePC s.rip 19 + 7#64) =
          v.regs.r15 + 2264#64 := by simp [Ea.offset, d, registerAt, c, lengthStore, b, outputSaved, a, lengthInput, tested, Regs.get, Regs.set]
      rw [show d.rip = sitePC s.rip 19 from rfl, addr]
      change registerAt d .rsi (v.regs.r15 + 2264#64) (sitePC s.rip 19 + 7#64) = e
      rw [adjacent _ 19 20 7 rfl]
    · rfl
  have seventh := immediate_move (u := e) entry written 20 21 live rfl .rdx 32 5 rfl rfl rfl
  have copyStart : canonical (copyPC s.rip) = true := by
    have h := offset_in (entry.codeValid (copyCode s) (by simp [imageRegions])) (by decide : 0 < 9)
    have inside : (copyCode s).Contains (copyPC s.rip) := by
      change (copyCode s).Contains ((copyCode s).base + 0#64) at h
      simpa only [BitVec.add_zero] using h
    exact (entry.codeGrant (copyCode s) (by simp [imageRegions]) _ inside).2
  have call : step instructions[21]! (idArguments s v) = idEntryState s v := by
    have goalPC : (idArguments s v).rip + 5#64 + (-10273#64) = copyPC s.rip := id_target s.rip
    change step ⟨.call (.rel (-10273#64)), 5⟩ (idArguments s v) = _
    refine (step_call_rel (s := idArguments s v) (len := 5) (-10273#64) live (goalPC.symm ▸ copyStart)).trans ?_
    have addr : (idArguments s v).regs.rsp = spillAddress s 7 := st
    change { idArguments s v with
      mem := (idArguments s v).mem.writeSize .q ((idArguments s v).regs.rsp - 8#64) ((idArguments s v).rip + 5#64)
      regs := (idArguments s v).regs.set .rsp ((idArguments s v).regs.rsp - 8#64)
      rip := (idArguments s v).rip + 5#64 + (-10273#64) } = _
    have advance : (idArguments s v).rip + 5#64 = idResume s.rip := adjacent _ 21 22 5 rfl
    rw [goalPC, advance, addr, spill_one_less]
    rfl
  have eighth := run_site (u := idArguments s v) entry written 21 live rfl (writeAccess s 21 (spillAddress s 8)) call (by
    change (⟨sitePC s.rip 21, 5, none, some (v.regs.rsp - 8#64, 8)⟩ : Access) = _
    rw [st, spill_one_less]
    rfl)
  exact first.append (second.append (third.append (fourth.append (fifth.append (sixth.append (seventh.append eighth))))))

end Discv5.EmitFound.X86_64
