import Proofs.Discv5ENRTextDecodeX86_64Convert
import Proofs.Discv5ENRTextDecodeX86_64Capacity
import Proofs.Discv5ENRTextDecode

namespace Discv5.ENRTextDecode.X86_64

open X86 Discv5.Baseline

def pushedBits (s : Cpu) := s.regs.r15.toNat+6
def accumulator (s : Cpu) (sextet : BitVec 6) : Address := push s.regs.r14 sextet
def outputByte (s : Cpu) (sextet : BitVec 6) : BitVec 8 :=
  ((accumulator s sextet) >>> (pushedBits s-8)).truncate 8

def emitTrace (base : Address) (s : Cpu) (sextet : BitVec 6) : List Access :=
  [plain base 254 4,plain base 258 3,plain base 261 4,plain base 265 4,plain base 269 2] ++
    if pushedBits s < 8 then [] else
    [plain base 271 4,plain base 275 3,plain base 278 3,plain base 281 3,
      writing base 284 4 s.regs.r13 1 ((outputByte s sextet).zeroExtend 64),plain base 288 3,plain base 291 2]

structure EmitFrame (s t : Cpu) (sextet : BitVec 6) : Prop where
  accumulator : t.regs.r14 = X86_64.accumulator s sextet
  held : t.regs.r15.toNat = if pushedBits s < 8 then pushedBits s else pushedBits s-8
  out : t.regs.r13 = if pushedBits s < 8 then s.regs.r13 else s.regs.r13+1#64
  mem : t.mem = if pushedBits s < 8 then s.mem else s.mem.write s.regs.r13 (outputByte s sextet)
  input : t.regs.rbx = s.regs.rbx
  left : t.regs.r12 = s.regs.r12
  record : t.regs.rbp = s.regs.rbp
  stack : t.regs.rsp = s.regs.rsp

private theorem cl_count (u : Cpu) (small : u.regs.rcx.toNat < 8) :
    Flags.shiftCount .q ((u.getReg .b .rcx).setWidth 8) = u.regs.rcx.toNat := by
  unfold Flags.shiftCount
  change ((u.regs.rcx &&& 255#64).setWidth 8).toNat % 64 = u.regs.rcx.toNat
  simp only [BitVec.toNat_setWidth,BitVec.toNat_and]
  change ((u.regs.rcx.toNat &&& (2^8-1)) % 2^8) % 64 = _
  rw [Nat.and_two_pow_sub_one_of_lt_two_pow (show u.regs.rcx.toNat < 2^8 by omega),
    Nat.mod_eq_of_lt (show u.regs.rcx.toNat < 2^8 by omega),
    Nat.mod_eq_of_lt (show u.regs.rcx.toNat < 64 by omega)]

set_option maxHeartbeats 5000000 in
theorem emit_step {s u : Cpu} (entry : Entry s) (start : Cursor s.rip 72 u)
    (sextet : BitVec 6) (known : u.regs.r8 = sextet.zeroExtend 64) (small : u.regs.r15.toNat < 8)
    (writeCode : 8 ≤ pushedBits u → ImageLoaded s.rip
      (u.mem.writeN u.regs.r13 ((outputByte u sextet).zeroExtend 64) 1)) :
    ∃ t, Retires s.rip u (emitTrace s.rip u sextet) t ∧ Cursor s.rip 52 t ∧ EmitFrame u t sextet := by
  let a := shiftUpdate u .shl .r14 (u.regs.r14 <<< (6:Nat)) 6 (sitePC s.rip 73)
  have pc72 : u.rip+4#64 = sitePC s.rip 73 := rip_advance start rfl
  obtain ⟨ra,ca⟩ := shiftLeftImm start .r14 6 4 rfl (by decide) pc72 rfl
  change Retires s.rip u [plain s.rip 254 4] a at ra
  change Cursor s.rip 73 a at ca
  let b := logicUpdate a .q .r14 (accumulator u sextet) (sitePC s.rip 74)
  have pc73 : a.rip+3#64 = sitePC s.rip 74 := rip_advance ca rfl
  have combine := orReg ca .r14 .r8 3 rfl pc73 rfl
  have bv : a.regs.get .r14 ||| a.regs.get .r8 = accumulator u sextet := by
    change u.regs.r14 <<< (6:Nat) ||| u.regs.r8 = _
    rw [known]
    rfl
  dsimp only at combine
  rw [bv] at combine
  obtain ⟨rb,cb⟩ := combine
  let c := updateFlags b .r15 (u.regs.r15+6#64) (Flags.add .q u.regs.r15 6 b.flags) (sitePC s.rip 75)
  have pc74 : b.rip+4#64 = sitePC s.rip 75 := rip_advance cb rfl
  obtain ⟨rc,cc⟩ := addImm cb .r15 6 4 rfl pc74 rfl
  let d := { (advance c (sitePC s.rip 76)) with
    flags := Flags.sub .q (c.getReg .q .r15) (Value.trunc .q 8) c.flags }
  have pc75 : c.rip+4#64 = sitePC s.rip 76 := rip_advance cc rfl
  obtain ⟨rd,cd⟩ := compareImm cc .q .r15 8 4 rfl pc75
  have count : (u.regs.r15+6#64).toNat = pushedBits u := by
    rw [BitVec.toNat_add]
    change (u.regs.r15.toNat+6) % 2^64 = _
    exact Nat.mod_eq_of_lt (by omega)
  have condition : Cc.eval .b d.flags = decide (pushedBits u < 8) := by
    change Cc.eval .b (Flags.sub .q (c.getReg .q .r15) (Value.trunc .q 8) c.flags) = _
    rw [cc_b_of_sub]
    simp only [Value.uval,trunc_full,get_full,Regs.get]
    change decide ((u.regs.r15+6#64).toNat < 8) = _
    rw [count]
  have pc76 := rip_advance cd (next:=77) rfl
  obtain ⟨re,ce⟩ := branch cd .b (-86) 2 rfl (relative_target cd 2 (-86) (next:=52) rfl) pc76
    (siteCanonical entry 52) _ condition
  by_cases hold : pushedBits u < 8
  · simp only [hold,decide_true,if_true] at re ce
    refine ⟨advance d (sitePC s.rip 52),?_,ce,?_⟩
    · simpa only [emitTrace,hold,if_true,List.append_nil] using ra.trans (rb.trans (rc.trans (rd.trans re)))
    · refine ⟨rfl,?_,?_,?_,rfl,rfl,rfl,rfl⟩
      · rw [if_pos hold]
        exact count
      · rw [if_pos hold]
        rfl
      · rw [if_pos hold]
        rfl
  simp only [hold,decide_false,Bool.false_eq_true,if_false] at re ce
  let e := advance d (sitePC s.rip 77)
  let held := u.regs.r15+6#64-8#64
  let f := updateFlags e .r15 held (Flags.sub .q e.regs.r15 8 e.flags) (sitePC s.rip 78)
  have pc77 : e.rip+4#64 = sitePC s.rip 78 := rip_advance ce rfl
  obtain ⟨rf,cf⟩ := subImm ce .r15 8 4 rfl pc77 rfl
  let g := update f .rax (accumulator u sextet) (sitePC s.rip 79)
  have pc78 : f.rip+3#64 = sitePC s.rip 79 := rip_advance cf rfl
  have copy1 := moveReg cf .q .rax .r14 3 rfl pc78 rfl
  simp only [get_full,full_view,Regs.get] at copy1
  change Retires s.rip f [plain s.rip 275 3] g ∧ Cursor s.rip 79 g at copy1
  obtain ⟨rg,cg⟩ := copy1
  let h := update g .rcx held (sitePC s.rip 80)
  have pc79 : g.rip+3#64 = sitePC s.rip 80 := rip_advance cg rfl
  have copy2 := moveReg cg .q .rcx .r15 3 rfl pc79 rfl
  simp only [get_full,full_view,Regs.get] at copy2
  change Retires s.rip g [plain s.rip 278 3] h ∧ Cursor s.rip 80 h at copy2
  obtain ⟨rh,ch⟩ := copy2
  have heldNat : held.toNat = pushedBits u-8 := by
    unfold held
    rw [BitVec.toNat_sub_of_le (by change 8 ≤ (u.regs.r15+6#64).toNat; rw [count]; omega),count]
    rfl
  have masked : Flags.shiftCount .q ((h.getReg .b .rcx).setWidth 8) = pushedBits u-8 := by
    have hNat : h.regs.rcx.toNat = pushedBits u-8 := heldNat
    rw [cl_count h (by rw [hNat]; unfold pushedBits; omega),hNat]
  have pc80 : h.rip+3#64 = sitePC s.rip 81 := rip_advance ch rfl
  let next := sitePC s.rip 81
  let shifted := (accumulator u sextet) >>> (pushedBits u-8)
  let j := if pushedBits u-8 = 0 then update h .rax shifted next
    else shiftUpdate h .shr .rax shifted (pushedBits u-8) next
  have shiftedRun := shiftRightCl ch .rax 3 rfl pc80 rfl
  dsimp only at shiftedRun
  rw [masked] at shiftedRun
  change Retires s.rip h [plain s.rip 281 3] j ∧ Cursor s.rip 81 j at shiftedRun
  obtain ⟨rj,cj⟩ := shiftedRun
  have jRegs : j.regs = h.regs.set .rax shifted := by
    unfold j
    split <;> rfl
  have jMem : j.mem = u.mem := by
    unfold j
    split <;> rfl
  have byteEq : ((j.regs.get .rax).truncate 8).zeroExtend 64 = (outputByte u sextet).zeroExtend 64 := by
    rw [jRegs]
    rfl
  have addrEq : Ea.addr {base := some .r13} j (sitePC s.rip 82) = u.regs.r13 := by
    change j.regs.r13 + 0#64 + 0#64 = _
    rw [jRegs]
    change u.regs.r13 + 0#64 + 0#64 = _
    simp
  have loaded : ImageLoaded s.rip (j.mem.writeN u.regs.r13 (((j.regs.get .rax).truncate 8).zeroExtend 64) 1) := by
    rw [jMem,byteEq]
    exact writeCode (by omega)
  have pc81 : j.rip+4#64 = sitePC s.rip 82 := rip_advance cj rfl
  obtain ⟨rk,ck⟩ := storeByte cj .rax _ 4 _ rfl rfl pc81 addrEq loaded
  have pc82 := rip_advance ck (next:=83) rfl
  obtain ⟨rl,cl⟩ := increment ck .r13 3 rfl pc82 rfl
  have jump := relative_target cl 2 (-108) (next:=52) rfl
  obtain ⟨rm,cm⟩ := jmp cl (-108) 2 rfl jump (siteCanonical entry 52)
  refine ⟨_,?_,cm,?_⟩
  · have sameEvent : [writing s.rip 284 4 u.regs.r13 1 (((j.regs.get .rax).truncate 8).zeroExtend 64)] =
        [writing s.rip 284 4 u.regs.r13 1 ((outputByte u sextet).zeroExtend 64)] := by rw [byteEq]
    have kRun : Retires s.rip j [writing s.rip 284 4 u.regs.r13 1 ((outputByte u sextet).zeroExtend 64)]
        ({ (advance j (sitePC s.rip 82)) with
          mem := j.mem.writeN u.regs.r13 ((j.regs.get .rax).truncate 8 |>.zeroExtend 64) 1 }) := by
      rw [← sameEvent]
      exact rk
    have run := ra.trans (rb.trans (rc.trans (rd.trans (re.trans
      (rf.trans (rg.trans (rh.trans (rj.trans (kRun.trans (rl.trans rm))))))))))
    simpa only [emitTrace,hold,if_false] using run
  · refine ⟨?_,?_,?_,?_,?_,?_,?_,?_⟩
    all_goals simp only [hold,if_false]
    · change j.regs.r14 = _
      rw [jRegs]
      rfl
    · change j.regs.r15.toNat = _
      rw [jRegs]
      exact heldNat
    · change j.regs.r13 + 1#64 = _
      rw [jRegs]
      rfl
    · change j.mem.writeN u.regs.r13 (((j.regs.get .rax).truncate 8).zeroExtend 64) 1 = _
      rw [jMem,byteEq]
      simp [Mem.writeN,BitVec.zeroExtend,BitVec.setWidth_setWidth_of_le]
    · change j.regs.rbx = _
      rw [jRegs]; rfl
    · change j.regs.r12 = _
      rw [jRegs]; rfl
    · change j.regs.rbp = _
      rw [jRegs]; rfl
    · change j.regs.rsp = _
      rw [jRegs]; rfl

end Discv5.ENRTextDecode.X86_64
