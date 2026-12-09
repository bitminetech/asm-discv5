import Proofs.Discv5EntrySetX86_64Capacity
import Proofs.Discv5EntrySetX86_64Frame

namespace Discv5.EntrySet.X86_64
open X86 Discv5.Baseline

set_option maxRecDepth 6000
set_option maxHeartbeats 1800000

def stackArithmetic (s : Cpu) (base : Address) (next : Site) (off : Address) (up : Bool) : Cpu :=
  let addr := s.regs.rsp + off
  let value := s.mem.readSize .q addr
  let updated := if up then value + 1#64 else value - 1#64
  let flags := if up then Flags.inc .q value s.flags else Flags.dec .q value s.flags
  {s with rip := sitePC base next, flags, mem := s.mem.writeN addr updated 8}

theorem stack_arithmetic {g : Grants} {initial s : Cpu} {i j : Site} (entry : Entry g initial)
    (cursor : Cursor initial.rip i s) (up : Bool) (off : Address) (len : Nat)
    (opcode : instructionAt i =
      ⟨.un (if up then UnKind.inc else .dec) .q (.mem {base := some .rsp,disp := off}),len⟩)
    (edge : BitVec.ofNat 64 offsets[i.val]!+BitVec.ofNat 64 len = BitVec.ofNat 64 offsets[j.val]!) :
    Replay initial.rip (continuation initial) s
      [.caller ⟨sitePC initial.rip i,len,some (s.regs.rsp+off,8),some (s.regs.rsp+off,8)⟩]
      (stackArithmetic s initial.rip j off up) := by
  apply retire_at entry cursor
  · rw [opcode]
    have mask (x : Address) : x &&& 18446744073709551615#64 = x := BitVec.and_allOnes
    cases up <;>
      simp [step,Cpu.stopped,cursor.live,stackArithmetic,Cpu.readOperand,Cpu.writeOperand,Cpu.readMem,
        Cpu.writeMem,Mem.writeSize,Flags.addResult,Flags.subResult,Value.trunc,
        show Size.mask .q = BitVec.allOnes 64 from rfl,Ea.addr,Ea.offset,Regs.get,Cpu.setFlags,Cpu.setRip,
        cursor.pc,site_add _ i j _ edge,mask]
  · rw [opcode]
    cases up <;>
      simp [observe,Ea.addr,Ea.offset,Regs.get,cursor.pc]

theorem byte_write_at {g : Grants} {initial s : Cpu} {i j : Site} (entry : Entry g initial)
    (cursor : Cursor initial.rip i s) (src : GPR) (ea : Ea) (a : Address) (len : Nat)
    (code : instructionAt i = ⟨.mov .b (.mem ea) (.reg src),len⟩) (unlocked : ea.lock = false)
    (address : ea.addr s (s.rip+BitVec.ofNat 64 len) = a)
    (edge : BitVec.ofNat 64 offsets[i.val]!+BitVec.ofNat 64 len = BitVec.ofNat 64 offsets[j.val]!) :
    Replay initial.rip (continuation initial) s [.caller ⟨sitePC initial.rip i,len,none,some (a,1)⟩]
      {s with rip := sitePC initial.rip j, mem := s.mem.writeSize .b a (s.getReg .b src)} := by
  apply retire_at entry cursor
  · rw [code,step_mov_mem_reg .b ea src cursor.live unlocked,address,cursor.pc,site_add _ i j _ edge]
  · rw [code]
    change (⟨s.rip,len,none,some (ea.addr s (s.rip+BitVec.ofNat 64 len),1)⟩ : Access) = _
    rw [address,cursor.pc]

theorem imm_at {g : Grants} {initial s : Cpu} {i j : Site} (entry : Entry g initial)
    (cursor : Cursor initial.rip i s) (dst : GPR) (value : Address) (len : Nat)
    (op : instructionAt i = ⟨.mov .d (.reg dst) (.imm value),len⟩)
    (edge : BitVec.ofNat 64 offsets[i.val]!+BitVec.ofNat 64 len = BitVec.ofNat 64 offsets[j.val]!) :
    Replay initial.rip (continuation initial) s [marked initial.rip i]
      (movePC s dst (Value.trunc .d value) (sitePC initial.rip j)) := by
  apply retire_at entry cursor
  · rw [op,step_mov_reg_imm .d dst value cursor.live,cursor.pc,site_add _ i j _ edge]
    simp [movePC,Value.writeView,Value.trunc,Size.mask,BitVec.and_assoc]
  · rw [op]
    exact congrArg (fun pc => (⟨pc,len,none,none⟩ : Access)) cursor.pc

private theorem below_or_same (x y : Address) (f : Flags) :
    Cc.be.eval (Flags.sub .q x y f) = decide (x ≤ y) := by
  change (Cc.b.eval (Flags.sub .q x y f) || (Flags.sub .q x y f).zf) = _
  rw [unsigned_below,Discv5.IPLAN.X86_64.sub_zf_q]
  by_cases eq : x=y
  · subst y
    simp
  · have neq : x.toNat ≠ y.toNat := fun h => eq (BitVec.eq_of_toNat_eq h)
    rw [beq_eq_false_iff_ne.mpr eq]
    by_cases lt : x<y
    · have le : x ≤ y := Nat.le_of_lt lt
      simp [lt,le]
    · have not_le : ¬x ≤ y := by
        have h : ¬x.toNat < y.toNat := lt
        change ¬x.toNat ≤ y.toNat
        omega
      simp [lt,not_le]

def shiftSelect (base : Address) (s : Cpu) : Cpu :=
  let j := s.mem.readSize .q (s.regs.rsp+8#64)
  let flags := Flags.sub .q j s.regs.r15 s.flags
  {s with flags,rip := sitePC base (if j ≤ s.regs.r15 then 53 else 46)}

theorem shift_gate {g : Grants} {initial s : Cpu} (entry : Entry g initial)
    (cursor : Cursor initial.rip 44 s) :
    Replay initial.rip (continuation initial) s
      [.caller ⟨sitePC initial.rip 44,5,some (s.regs.rsp+8#64,8),none⟩,marked initial.rip 45]
      (shiftSelect initial.rip s) := by
  let base := initial.rip
  let top := s.mem.readSize .q (s.regs.rsp+8#64)
  let u := {s with flags := Flags.sub .q top s.regs.r15 s.flags,rip := sitePC base 45}
  have compare : Replay base (continuation initial) s
      [.caller ⟨sitePC initial.rip 44,5,some (s.regs.rsp+8#64,8),none⟩] u := by
    apply retire_at entry cursor
    · change step ⟨.bin .cmp .q (.mem {base := some .rsp,disp := 8}) (.reg .r15),5⟩ s = _
      have stepTo : s.rip+5#64 = sitePC initial.rip 45 := by
        rw [cursor.pc,site_add initial.rip 44 45 5#64 (by decide)]
      have mask (x : Address) : x &&& 18446744073709551615#64 = x := BitVec.and_allOnes
      simp [step,Cpu.stopped,cursor.live,Cpu.readOperand,Cpu.getReg,Value.trunc,
        show Size.mask .q = BitVec.allOnes 64 from rfl,Ea.addr,Ea.offset,Regs.get,top,u,base,
        Cpu.setFlags,Cpu.setRip,Cpu.readMem,wellFormed2,Operand.locked,Operand.isMem,stepTo,mask]
    · change (⟨s.rip,5,some (s.regs.rsp+0#64+8#64,8),none⟩ : Access) = _
      simp only [cursor.pc,BitVec.add_zero]
  have mid : Cursor base 45 u := ⟨cursor.loaded,cursor.live,rfl⟩
  have test : Cc.be.eval u.flags = decide (top ≤ s.regs.r15) := below_or_same _ _ _
  change Replay base (continuation initial) s _ (u.setRip (sitePC base (if top ≤ s.regs.r15 then 53 else 46)))
  by_cases finished : top ≤ s.regs.r15
  · rw [if_pos finished]
    exact compare.append (branch_at (j:=53) entry mid .be 35 2 true rfl
      (test.trans (decide_eq_true_eq.mpr finished)) (by decide))
  · rw [if_neg finished]
    exact compare.append (branch_at (j:=46) entry mid .be 35 2 false rfl
      (test.trans (decide_eq_false_iff_not.mpr finished)) (by decide))

end Discv5.EntrySet.X86_64
