import Proofs.Discv5ShellEndpointX86_64Finish

namespace Discv5.ShellEndpoint.X86_64

open X86 Discv5.Baseline
open Discv5.Action.X86_64 (Access)
open Discv5.Zero.X86_64 (Grants)
open Discv5.ShellSockaddr.X86_64 (memory sitePC site_add putReg branch)

set_option maxRecDepth 6500
set_option maxHeartbeats 5500000
set_option linter.unusedSimpArgs false

def leadingValue (s : Cpu) : Address :=
  s.mem.readSize .q (input s+8#64) ||| s.mem.readSize .w (input s+16#64)

def merged (s : Cpu) (value pc : Address) : Cpu :=
  let (af,u) := s.undefBit
  { u with regs := s.regs.set .rdx value, flags := Flags.logic .q value af s.flags, rip := pc }

theorem merge {profile : Profile} {g : Grants} {s t : Cpu} {off : Nat}
    (entry : Entry profile g s) (cur : Cursor profile s off t) (same : Stable s t)
    (left : t.regs.rdx = s.mem.readSize .q (input s+8#64))
    (right : t.regs.rcx = s.mem.readSize .w (input s+16#64)) (hit : At profile off mergePrefix) :
    let after := merged t (leadingValue s) (sitePC s.rip (off+3))
    Cursor profile s (off+3) after ∧ Stable s after ∧
      after.flags.zf = lowPrefix s ∧
      Segment profile s.rip (continuation s) t [plain s off 3] after := by
  dsimp only
  have sem : step mergePrefix t = merged t (leadingValue s) (sitePC s.rip (off+3)) := by
    rw [mergePrefix, step_or_reg_reg (s := t) (len := 3) .q .rdx .rcx cur.live, cur.pc, site_add]
    simp only [merged, Cpu.undefBit, Oracle.draw, Cpu.getReg, Value.trunc_q, Value.writeView_q]
    change { t with
      regs := t.regs.set .rdx (t.regs.rdx ||| t.regs.rcx)
      flags := Flags.logic .q (t.regs.rdx ||| t.regs.rcx) (t.oracle.bits t.oracle.cursor) t.flags
      oracle := {t.oracle with cursor := t.oracle.cursor+1}
      rip := sitePC s.rip (off+3) } = _
    rw [left, right]
    rfl
  have keeps : Stable s (merged t (leadingValue s) (sitePC s.rip (off+3))) := by
    refine ⟨?_, same.effects⟩
    intro r a b c
    change (t.regs.set .rdx (leadingValue s)).get r = _
    rw [Regs.get_set_ne _ _ _ _ (Ne.symm c)]
    exact same.regs r a b c
  refine ⟨⟨rfl,cur.live,cur.frame⟩, keeps, ?_, at_step entry cur hit sem ?_⟩
  · change (Value.trunc .q (leadingValue s) == 0#64) = _
    rw [Value.trunc_q]
    rfl
  · exact congrArg (fun pc => (⟨pc,3,none,none⟩ : Access)) cur.pc

private theorem trunc16_sub (a b : Address) :
    (a-b).truncate 16 = a.truncate 16 - b.truncate 16 := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.truncate, BitVec.toNat_setWidth, BitVec.toNat_sub]
  rw [Nat.mod_mod_of_dvd _ (by decide : 2^16 ∣ 2^64)]
  have ax := a.isLt
  have bx := b.isLt
  omega

theorem low16 (v : Address) : Value.trunc .w v = (v.truncate 16).zeroExtend 64 := by
  apply BitVec.eq_of_toNat_eq
  simp only [Value.trunc, BitVec.toNat_and, BitVec.zeroExtend, BitVec.truncate, BitVec.toNat_setWidth]
  change v.toNat &&& (2 ^ 16 - 1) = (v.toNat % 2 ^ 16) % 2 ^ 64
  have small := Nat.mod_lt v.toNat (by decide : 0 < 2 ^ 16)
  rw [Nat.and_two_pow_sub_one_eq_mod, Nat.mod_eq_of_lt (show v.toNat % 2 ^ 16 < 2 ^ 64 by omega)]

theorem marker_flag (s : Cpu) (f : Flags) :
    (Flags.sub .w (s.mem.readSize .w (input s+18#64)) (Value.trunc .w (-1#64)) f).zf =
      mappedTag s := by
  let a := s.mem.readSize .w (input s+18#64)
  change (Value.trunc .w (Value.trunc .w (a-65535#64)) == 0#64) = (a == 65535#64)
  rw [Value.trunc_trunc, low16, trunc16_sub]
  apply Bool.eq_iff_iff.mpr
  simp only [beq_iff_eq]
  constructor
  · intro h
    have diff : a.truncate 16 - 65535#16 = 0#16 := by
      have eq := congrArg (BitVec.truncate 16) h
      simpa [BitVec.truncate, BitVec.zeroExtend] using eq
    have low : a.truncate 16 = 65535#16 := by
      simpa [diff] using (BitVec.sub_add_cancel (a.truncate 16) 65535#16).symm
    have exact := narrow_read s.mem (input s+18#64) .w .w (by decide)
    change Value.trunc .w a = a at exact
    rw [low16, low] at exact
    exact exact.symm
  · intro h
    simp [h]

theorem check_marker {profile : Profile} {g : Grants} {s t : Cpu} {off : Nat}
    (entry : Entry profile g s) (cur : Cursor profile s off t) (same : Stable s t)
    (hit : At profile off compareMarker) :
    let flags := Flags.sub .w (s.mem.readSize .w (input s+18#64)) (Value.trunc .w (-1#64)) t.flags
    let after := setFlagsAt t flags (sitePC s.rip (off+5))
    Cursor profile s (off+5) after ∧ Stable s after ∧ after.flags.zf = mappedTag s ∧
      Segment profile s.rip (continuation s) t [reading s off 5 18 2] after := by
  dsimp only
  let ea : Ea := {base := some .rdi, disp := 18#64}
  have address : ea.addr t (t.rip+BitVec.ofNat 64 5) = input s+18#64 := by
    simp [ea, Ea.addr, Ea.offset, show t.regs.get .rdi = input s from same.input]
  have sem : step compareMarker t = setFlagsAt t
      (Flags.sub .w (s.mem.readSize .w (input s+18#64)) (Value.trunc .w (-1#64)) t.flags) (sitePC s.rip (off+5)) := by
    change step ⟨.bin .cmp .w (.mem ea) (.imm (-1#64)), 5⟩ t = _
    rw [step_cmp_mem_imm _ _ _ cur.live rfl, address,
      read_input entry cur 18 .w (by decide), cur.pc, site_add]
    rfl
  refine ⟨⟨rfl,cur.live,cur.frame⟩, same.flags _ _ rfl, marker_flag s _, at_step entry cur hit sem ?_⟩
  change (⟨t.rip,5,some (ea.addr t (t.rip+BitVec.ofNat 64 5),2),none⟩ : Access) = _
  rw [address, cur.pc]
  rfl

end Discv5.ShellEndpoint.X86_64
