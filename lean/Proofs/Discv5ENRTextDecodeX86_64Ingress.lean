import Proofs.Discv5ENRTextDecodeX86_64Scalar
import X86.Program

namespace Discv5.ENRTextDecode.X86_64

open X86 Discv5.Baseline

set_option maxRecDepth 3000 in
theorem siteCanonical {s : Cpu} (entry : Entry s) (i : Fin 119) :
    canonical (sitePC s.rip i) = true := by
  apply entry.codeCanonical
  have bound : offsets[i.val]! < 414 :=
    (show ∀ i : Fin 119, offsets[i.val]! < 414 from by decide +kernel) i
  have valid := entry.codeExtent
  change s.rip.toNat + 414 ≤ 2^64 at valid
  change s.rip.toNat ≤ (sitePC s.rip i).toNat ∧ (sitePC s.rip i).toNat < s.rip.toNat + 414
  simp only [sitePC,BitVec.toNat_add,BitVec.toNat_ofNat]
  rw [Nat.mod_eq_of_lt (show offsets[i.val]! < 2^64 by omega),
    Nat.mod_eq_of_lt (show s.rip.toNat + offsets[i.val]! < 2^64 by omega)]
  omega

theorem full_view (x y : Address) : Value.writeView .q x y = y := rfl

theorem get_full (s : Cpu) (r : GPR) : s.getReg .q r = s.regs.get r :=
  BitVec.and_allOnes

theorem trunc_full (x : Address) : Value.trunc .q x = x :=
  BitVec.and_allOnes

def ingress (base text : Address) : List Access :=
  [plain base 14 3, plain base 17 5, reading base 22 4 (text+16#64) 8,
    plain base 26 4, plain base 30 6]

set_option maxHeartbeats 2000000 in
theorem read_count {s u : Cpu} (entry : Entry s) (start : Cursor s.rip 7 u) :
    ∃ t, Retires s.rip u (ingress s.rip u.regs.rdi) t ∧
      Cursor s.rip (if (count u).toNat < 4 then 89 else 12) t ∧
      t.regs = (((u.regs.set .rbp u.regs.rsi).set .rax 5).set .r12 (count u)) ∧ t.mem = u.mem := by
  let a := update u .rbp u.regs.rsi (sitePC s.rip 8)
  have pc7 : u.rip + 3#64 = sitePC s.rip 8 := rip_advance start rfl
  have one := moveReg start .q .rbp .rsi 3 rfl pc7 rfl
  simp only [get_full,full_view] at one
  obtain ⟨ra,ca⟩ := one
  let b := update a .rax 5 (sitePC s.rip 9)
  have pc8 : a.rip + 5#64 = sitePC s.rip 9 := rip_advance ca rfl
  have two := moveImm ca .d .rax 5 5 rfl pc8 rfl
  change Retires s.rip a [plain s.rip 17 5] b ∧ Cursor s.rip 9 b at two
  obtain ⟨rb,cb⟩ := two
  let c := update b .r12 (count u) (sitePC s.rip 10)
  have pc9 : b.rip + 4#64 = sitePC s.rip 10 := rip_advance cb rfl
  have addrEq : Ea.addr {base := some .rdi, disp := 16} b (sitePC s.rip 10) = u.regs.rdi + 16#64 := by
    simp [Ea.addr,Ea.offset,b,a,update,Regs.get,Regs.set]
  have three := moveLoad cb .q .r12 {base := some .rdi, disp := 16} 4 _ rfl rfl pc9 addrEq rfl
  simp only [full_view] at three
  change Retires s.rip b [reading s.rip 22 4 (u.regs.rdi+16#64) 8] c ∧ Cursor s.rip 10 c at three
  obtain ⟨rc,cc⟩ := three
  let d := { (advance c (sitePC s.rip 11)) with flags := Flags.sub .q (count u) 4 c.flags }
  have pc10 : c.rip + 4#64 = sitePC s.rip 11 := rip_advance cc rfl
  have four := compareImm cc .q .r12 4 4 rfl pc10
  simp only [get_full,trunc_full] at four
  change Retires s.rip c [plain s.rip 26 4] d ∧ Cursor s.rip 11 d at four
  obtain ⟨rd,cd⟩ := four
  have pc11 : d.rip + 6#64 = sitePC s.rip 12 := rip_advance cd rfl
  have target : d.rip + 6#64 + 278#64 = sitePC s.rip 89 := by
    rw [cd.rip]
    change s.rip + 30#64 + 6#64 + 278#64 = s.rip + 314#64
    rw [BitVec.add_assoc,BitVec.add_assoc]
    rfl
  have cf : Cc.eval .b d.flags = decide ((count u).toNat < 4) := by
    change decide (Value.uval .q (count u) < Value.uval .q 4#64) = _
    simp [Value.uval]
  obtain ⟨re,ce⟩ := branch cd .b 278 6 rfl target pc11 (siteCanonical entry 89) _ cf
  refine ⟨_,ra.trans (rb.trans (rc.trans (rd.trans re))),?_,rfl,rfl⟩
  by_cases small : (count u).toNat < 4
  · simpa only [small,if_pos,decide_true] using ce
  · simpa only [small,if_neg,decide_false] using ce

end Discv5.ENRTextDecode.X86_64
