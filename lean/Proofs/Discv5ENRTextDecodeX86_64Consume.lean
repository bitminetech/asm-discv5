import Proofs.Discv5ENRTextDecodeX86_64Emit

namespace Discv5.ENRTextDecode.X86_64

open X86 Discv5.Baseline

private theorem is_zero_q (x : Address) (f : Flags) (u : Bool) :
    Cc.eval .e (Flags.logic .q x u f) = decide (x = 0#64) := by
  change Value.isZero .q x = _
  apply Bool.eq_iff_iff.mpr
  simp [Value.isZero]

def decodeCheck (base : Address) : List Access := [plain base 185 3,plain base 188 2]

private theorem decode_check {s u : Cpu} (entry : Entry s) (start : Cursor s.rip 52 u) :
    ∃ t, Retires s.rip u (decodeCheck s.rip) t ∧
      Cursor s.rip (if u.regs.r12 = 0#64 then 84 else 54) t ∧ t.regs = u.regs ∧ t.mem = u.mem := by
  have pc52 : u.rip+3#64 = sitePC s.rip 53 := rip_advance start rfl
  obtain ⟨ra,ca⟩ := testReg start .r12 3 rfl pc52
  have pc53 := rip_advance ca (next:=54) rfl
  obtain ⟨rb,cb⟩ := branch ca .e 103 2 rfl (relative_target ca 2 103 (next:=84) rfl) pc53
    (siteCanonical entry 84) _ (is_zero_q u.regs.r12 u.flags (u.oracle.bits u.oracle.cursor))
  refine ⟨_,ra.trans rb,?_,rfl,rfl⟩
  by_cases empty : u.regs.r12 = 0#64
  · simpa only [empty,if_true,decide_true] using cb
  · simpa only [empty,if_false,decide_false] using cb

theorem decode_done {s u : Cpu} (entry : Entry s) (start : Cursor s.rip 52 u)
    (empty : u.regs.r12 = 0#64) :
    ∃ t, Retires s.rip u (decodeCheck s.rip) t ∧ Cursor s.rip 84 t ∧ t.regs = u.regs ∧ t.mem = u.mem := by
  obtain ⟨t,run,next,regs,mem⟩ := decode_check entry start
  exact ⟨t,run,by simpa only [if_pos empty] using next,regs,mem⟩

def consumeTrace (base addr : Address) (byte : BitVec 8) : List Access :=
  decodeCheck base ++ [reading base 190 3 addr 1,plain base 193 3,plain base 196 3] ++ convertTrace base byte

set_option maxHeartbeats 2000000 in
theorem consume_byte {s u : Cpu} (entry : Entry s) (start : Cursor s.rip 52 u)
    (more : u.regs.r12 ≠ 0#64) (sextet : BitVec 6) (symbol : alphabet (u.mem.read u.regs.rbx) = some sextet) :
    ∃ t, Retires s.rip u (consumeTrace s.rip u.regs.rbx (u.mem.read u.regs.rbx)) t ∧
      Cursor s.rip 72 t ∧ t.mem = u.mem ∧
      t.regs = ((((u.regs.set .rdx ((u.mem.read u.regs.rbx).zeroExtend 64)).set .rbx
        (u.regs.rbx+1#64)).set .r12 (u.regs.r12-1#64)).set .r8 (sextet.zeroExtend 64)) := by
  obtain ⟨v,rv,cv,regs,mem⟩ := decode_check entry start
  rw [if_neg more] at cv
  let byte := u.mem.read u.regs.rbx
  let a := update v .rdx (byte.zeroExtend 64) (sitePC s.rip 55)
  have pc54 : v.rip+3#64 = sitePC s.rip 55 := rip_advance cv rfl
  have addr : Ea.addr {base := some .rbx} v (sitePC s.rip 55) = u.regs.rbx := by
    simp [Ea.addr,Ea.offset,Regs.get,regs]
  have load := loadByte cv .rdx _ 3 _ rfl rfl pc54 addr rfl
  have value := loadByteValue v .rdx u.regs.rbx
  rw [mem] at value
  dsimp only at load
  rw [value] at load
  obtain ⟨ra,ca⟩ := load
  let b := updateFlags a .rbx (a.regs.rbx+1#64) (Flags.inc .q a.regs.rbx a.flags) (sitePC s.rip 56)
  have pc55 : a.rip+3#64 = sitePC s.rip 56 := rip_advance ca rfl
  obtain ⟨rb,cb⟩ := increment ca .rbx 3 rfl pc55 rfl
  let c := updateFlags b .r12 (b.regs.r12-1#64) (Flags.dec .q b.regs.r12 b.flags) (sitePC s.rip 57)
  have pc56 : b.rip+3#64 = sitePC s.rip 57 := rip_advance cb rfl
  obtain ⟨rc,cc⟩ := decrement cb .r12 3 rfl pc56 rfl
  obtain ⟨t,rt,ct,frame,result⟩ := convert_class entry cc byte rfl sextet symbol
  refine ⟨t,rv.trans (ra.trans (rb.trans (rc.trans rt))),ct,frame.memory.trans mem,?_⟩
  rw [frame.registers,result]
  change ((((v.regs.set .rdx (byte.zeroExtend 64)).set .rbx (v.regs.rbx+1#64)).set .r12
    (v.regs.r12-1#64)).set .r8 (sextet.zeroExtend 64)) = _
  rw [regs]

end Discv5.ENRTextDecode.X86_64
