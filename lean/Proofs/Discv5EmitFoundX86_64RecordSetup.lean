import Proofs.Discv5EmitFoundX86_64IdCopy

namespace Discv5.EmitFound.X86_64
open X86 Discv5.Baseline
open Discv5.Bucket.X86_64 (offset_in spillAddress spill_one_less)
attribute [local irreducible] byteList
set_option linter.unusedSimpArgs false
set_option maxRecDepth 8000
set_option maxHeartbeats 3000000

def recordDest (s w : Cpu) : Cpu := registerAt w .rdi (w.regs.r12 + 56#64) (sitePC s.rip 23)
def recordOffset (s w : Cpu) : Cpu := registerAt (recordDest s w) .rsi
  (w.mem.readSize .q (w.regs.rbx + 8#64)) (sitePC s.rip 24)
def recordSource (s w : Cpu) : Cpu :=
  let v := recordOffset s w
  let sum := v.regs.rsi + v.regs.rbx
  arithmeticAt v .rsi sum (sitePC s.rip 25) (Flags.add .q v.regs.rsi v.regs.rbx v.flags)
def recordArguments (s w : Cpu) : Cpu := registerAt (recordSource s w) .rdx w.regs.rbp (sitePC s.rip 26)
def recordEntryState (s w : Cpu) : Cpu :=
  let v := recordArguments s w
  {v with
    regs := v.regs.set .rsp (spillAddress s 8)
    mem := v.mem.writeSize .q (spillAddress s 8) (copyResume s.rip)
    rip := copyPC s.rip}
def recordSetupTrace (s w : Cpu) : List Access :=
  [plain s 22, readAccess s 23 (w.regs.rbx + 8#64), plain s 24, plain s 25,
    writeAccess s 26 (spillAddress s 8)]

theorem prepare_record {g : Grants} {actual : Nat} {s w : Cpu} (entry : Entry g actual s)
    (frame : AuthorityFrame s w.mem) (live : w.ms = none) (pc : w.rip = idResume s.rip)
    (st : w.regs.rsp = spillAddress s 7) :
    Replay s.rip (continuation s) w (recordSetupTrace s w) (recordEntryState s w) := by
  let a := recordDest s w
  let b := recordOffset s w
  let c := recordSource s w
  have first : Replay s.rip (continuation s) w [plain s 22] a := by
    apply run_site entry frame 22 live pc
    · change step ⟨.lea .q .rdi {base := some .r12, disp := 56}, 5⟩ w = _
      rw [step_lea (s := w) (len := 5) .q .rdi ({base := some .r12, disp := 56} : Ea) live rfl, pc]
      rw [show idResume s.rip + 5#64 = sitePC s.rip 23 from adjacent _ 22 23 5 rfl]
      simp [a, recordDest, registerAt, Ea.offset, Regs.get, Value.writeView]
    · change (⟨w.rip, 5, none, none⟩ : Access) = _
      rw [pc]
      rfl
  have second := load_word (u := a) entry frame 23 24 live rfl .rsi {base := some .rbx, disp := 8}
    4 rfl rfl rfl (w.regs.rbx + 8#64) (w.mem.readSize .q (w.regs.rbx + 8#64))
    (by simp [Ea.addr, Ea.offset, a, recordDest, registerAt, Regs.get, Regs.set]) rfl
  have third : Replay s.rip (continuation s) b [plain s 24] c := by
    apply run_site (u := b) entry frame 24 live rfl
    · change step ⟨.bin .add .q (.reg .rsi) (.reg .rbx), 3⟩ b = _
      rw [step_add_reg_reg (s := b) (len := 3) .q .rsi .rbx live]
      simp only [Cpu.getReg, Value.trunc_q, Value.writeView_q, Flags.addResult, Regs.get]
      change arithmeticAt b .rsi (b.regs.rsi + b.regs.rbx) (b.rip + 3#64)
        (Flags.add .q b.regs.rsi b.regs.rbx b.flags) = _
      rw [show b.rip + 3#64 = sitePC s.rip 25 from adjacent _ 24 25 3 rfl]
      rfl
    · rfl
  have fourth := register_move (u := c) entry frame 25 26 live rfl .rdx .rbp 3 rfl rfl
  have copyStart : canonical (copyPC s.rip) = true := by
    have h := offset_in (entry.codeValid (copyCode s) (by simp [imageRegions])) (by decide : 0 < 9)
    have inside : (copyCode s).Contains (copyPC s.rip) := by
      change (copyCode s).Contains ((copyCode s).base + 0#64) at h
      simpa only [BitVec.add_zero] using h
    exact (entry.codeGrant (copyCode s) (by simp [imageRegions]) _ inside).2
  have call : step instructions[26]! (recordArguments s w) = recordEntryState s w := by
    have goalPC : (recordArguments s w).rip + 5#64 + (-10293#64) = copyPC s.rip := copy_target s.rip
    change step ⟨.call (.rel (-10293#64)), 5⟩ (recordArguments s w) = _
    refine (step_call_rel (s := recordArguments s w) (len := 5) (-10293#64) live (goalPC.symm ▸ copyStart)).trans ?_
    have addr : (recordArguments s w).regs.rsp = spillAddress s 7 := st
    change { recordArguments s w with
      mem := (recordArguments s w).mem.writeSize .q ((recordArguments s w).regs.rsp - 8#64) ((recordArguments s w).rip + 5#64)
      regs := (recordArguments s w).regs.set .rsp ((recordArguments s w).regs.rsp - 8#64)
      rip := (recordArguments s w).rip + 5#64 + (-10293#64) } = _
    have advance : (recordArguments s w).rip + 5#64 = copyResume s.rip := adjacent _ 26 27 5 rfl
    rw [goalPC, advance, addr, spill_one_less]
    rfl
  have fifth := run_site (u := recordArguments s w) entry frame 26 live rfl
    (writeAccess s 26 (spillAddress s 8)) call (by
      change (⟨sitePC s.rip 26, 5, none, some (w.regs.rsp - 8#64, 8)⟩ : Access) = _
      rw [st, spill_one_less]
      rfl)
  exact first.append (second.append (third.append (fourth.append fifth)))

end Discv5.EmitFound.X86_64
