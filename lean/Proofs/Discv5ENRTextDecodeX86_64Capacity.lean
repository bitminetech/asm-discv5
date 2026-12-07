import Proofs.Discv5ENRTextDecodeX86_64Length

namespace Discv5.ENRTextDecode.X86_64

open X86 Discv5.Baseline

def outputSize (s : Cpu) : Address := s.mem.readN s.regs.rbp 8
def needed (s : Cpu) : Nat := 3*s.regs.r12.toNat / 4
def capacitySetupTrace (base dest : Address) : List Access :=
  [plain base 401 4, plain base 405 4, plain base 409 5,
   plain base 147 5, reading base 152 4 dest 8, plain base 156 4]

private theorem calculated_need (n : Address) (small : n.toNat < 2^62) :
    ((n + n*2#64) >>> (2:Nat)).toNat = 3*n.toNat / 4 := by
  simp only [BitVec.toNat_ushiftRight, BitVec.toNat_add, BitVec.toNat_mul, BitVec.toNat_ofNat]
  rw [show 2 % 2^64 = 2 by decide]
  rw [Nat.mod_eq_of_lt (show n.toNat*2 < 2^64 by omega),
    Nat.mod_eq_of_lt (show n.toNat+n.toNat*2 < 2^64 by omega),Nat.shiftRight_eq_div_pow]
  omega

set_option maxHeartbeats 2000000 in
theorem capacity_setup {s u : Cpu} (entry : Entry s) (start : Cursor s.rip 116 u)
    (small : u.regs.r12.toNat < 2^62) :
    ∃ t, Retires s.rip u (capacitySetupTrace s.rip u.regs.rbp) t ∧ Cursor s.rip 46 t ∧
      t.regs = (((u.regs.set .rcx (BitVec.ofNat 64 (needed u))).set .rax 1).set .rdx (outputSize u-24#64)) ∧
      t.flags.cf = decide ((outputSize u).toNat < 24) ∧ t.mem = u.mem := by
  let triple := u.regs.r12 + u.regs.r12*2#64
  let a := update u .rcx triple (sitePC s.rip 117)
  have pc41 : u.rip+4#64 = sitePC s.rip 117 := rip_advance start rfl
  have ea : Ea.offset {base := some .r12,index := some .r12,scale := .s2} u (sitePC s.rip 117) = triple := by
    simp [Ea.offset,Regs.get,Scale.toVal,triple]
  have setup := lea start .q .rcx _ 4 triple rfl rfl pc41 ea rfl
  change Retires s.rip u [plain s.rip 401 4] a ∧ Cursor s.rip 117 a at setup
  obtain ⟨ra,ca⟩ := setup
  let q := triple >>> (2:Nat)
  let b := shiftUpdate a .shr .rcx q 2 (sitePC s.rip 118)
  have pc42 : a.rip+4#64 = sitePC s.rip 118 := rip_advance ca rfl
  have shift := shiftRightImm ca .rcx 2 4 rfl (by decide) pc42 rfl
  change Retires s.rip a [plain s.rip 405 4] b ∧ Cursor s.rip 118 b at shift
  obtain ⟨rb,cb⟩ := shift
  obtain ⟨jump, resumed⟩ := jmp cb (-267) 5 rfl (relative_target cb 5 (-267) (next := 43) rfl)
    (siteCanonical entry 43)
  let resumedState := advance b (sitePC s.rip 43)
  let c := update resumedState .rax 1 (sitePC s.rip 44)
  have pc43 : resumedState.rip+5#64 = sitePC s.rip 44 := rip_advance resumed rfl
  have constant := moveImm resumed .d .rax 1 5 rfl pc43 rfl
  change Retires s.rip resumedState [plain s.rip 147 5] c ∧ Cursor s.rip 44 c at constant
  obtain ⟨rc,cc⟩ := constant
  let d := update c .rdx (outputSize u) (sitePC s.rip 45)
  have pc44 : c.rip+4#64 = sitePC s.rip 45 := rip_advance cc rfl
  have addr : Ea.addr {base := some .rbp} c (sitePC s.rip 45) = u.regs.rbp := by
    change u.regs.rbp + 0#64 + 0#64 = _
    simp
  have load := moveLoad cc .q .rdx _ 4 u.regs.rbp rfl rfl pc44 addr rfl
  change Retires s.rip c [reading s.rip 152 4 u.regs.rbp 8] d ∧ Cursor s.rip 45 d at load
  obtain ⟨rd,cd⟩ := load
  have pc45 : d.rip+4#64 = sitePC s.rip 46 := rip_advance cd rfl
  obtain ⟨re,ce⟩ := subImm cd .rdx 24 4 rfl pc45 rfl
  have bits : q = BitVec.ofNat 64 (needed u) := by
    apply BitVec.eq_of_toNat_eq
    have h := calculated_need u.regs.r12 small
    have fit : needed u < 2^64 := by unfold needed; omega
    rw [BitVec.toNat_ofNat,Nat.mod_eq_of_lt fit]
    exact h
  refine ⟨_,ra.trans (rb.trans (jump.trans (rc.trans (rd.trans re)))),ce,?_,?_,rfl⟩
  · change (((u.regs.set .rcx q).set .rax 1).set .rdx (outputSize u-24#64)) = _
    rw [bits]
  · change Flags.subCF .q (outputSize u) 24 = _
    simp [Flags.subCF,Value.uval]

def capacityTrace (base : Address) (size bytes : Nat) : List Access :=
  [plain base 160 6] ++ if size < 24 then [] else
  [plain base 166 3,plain base 169 6] ++ if size < 24+bytes then [] else
  [plain base 175 4,plain base 179 3,plain base 182 3]

set_option maxHeartbeats 3000000 in
theorem check_capacity {s u : Cpu} (entry : Entry s) (start : Cursor s.rip 46 u)
    (size bytes : Nat) (sizeFit : size < 2^64) (bytesFit : bytes < 2^64)
    (capacity : u.regs.rdx = BitVec.ofNat 64 size - 24#64) (need : u.regs.rcx = BitVec.ofNat 64 bytes)
    (carry : u.flags.cf = decide (size < 24)) :
    ∃ t, Retires s.rip u (capacityTrace s.rip size bytes) t ∧
      Cursor s.rip (if size < 24+bytes then 89 else 52) t ∧
      t.regs = (if size < 24+bytes then u.regs else
        (((u.regs.set .r13 (u.regs.rbp+24#64)).set .r14 0).set .r15 0)) ∧ t.mem = u.mem := by
  have taken : Cc.eval .b u.flags = decide (size < 24) := carry
  have pc46 := rip_advance start (next:=47) rfl
  obtain ⟨ra,ca⟩ := branch start .b 148 6 rfl (relative_target start 6 148 (next:=89) rfl) pc46
    (siteCanonical entry 89) _ taken
  by_cases noHeader : size < 24
  · have tooSmall : size < 24+bytes := by omega
    simp only [noHeader,decide_true,if_true] at ra ca
    exact ⟨advance u (sitePC s.rip 89),
      by simpa only [capacityTrace,noHeader,if_true,List.append_nil] using ra,
      by simpa only [tooSmall,if_true] using ca,by rw [if_pos tooSmall]; rfl,rfl⟩
  simp only [noHeader,decide_false,Bool.false_eq_true,if_false] at ra ca
  let a := advance u (sitePC s.rip 47)
  have pc47 : a.rip+3#64 = sitePC s.rip 48 := rip_advance ca rfl
  obtain ⟨rb,cb⟩ := compareReg ca .q .rdx .rcx 3 rfl pc47
  let b := {(advance a (sitePC s.rip 48)) with flags := Flags.sub .q (a.getReg .q .rdx) (a.getReg .q .rcx) a.flags}
  have check : Cc.eval .b b.flags = decide (size < 24+bytes) := by
    change Cc.eval .b (Flags.sub .q (u.getReg .q .rdx) (u.getReg .q .rcx) u.flags) = _
    simp only [cc_b_of_sub,Value.uval,trunc_full,get_full,Regs.get,capacity,need,BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt bytesFit]
    rw [BitVec.toNat_sub_of_le (by
      change 24 ≤ size % 2^64
      rw [Nat.mod_eq_of_lt sizeFit]
      omega)]
    change decide (size % 2^64-24 < bytes) = _
    rw [Nat.mod_eq_of_lt sizeFit]
    exact Bool.eq_iff_iff.mpr (by simp only [decide_eq_true_eq]; omega)
  have pc48 := rip_advance cb (next:=49) rfl
  obtain ⟨rc,cc⟩ := branch cb .b 139 6 rfl (relative_target cb 6 139 (next:=89) rfl) pc48
    (siteCanonical entry 89) _ check
  by_cases tooSmall : size < 24+bytes
  · simp only [tooSmall,decide_true,if_true] at rc cc
    refine ⟨advance b (sitePC s.rip 89),?_,?_,?_,rfl⟩
    · simpa only [capacityTrace,noHeader,tooSmall,if_false,if_true,List.append_nil] using ra.trans (rb.trans rc)
    · simpa only [tooSmall,if_true] using cc
    · rw [if_pos tooSmall]
      rfl
  simp only [tooSmall,decide_false,Bool.false_eq_true,if_false] at rc cc
  let c := advance b (sitePC s.rip 49)
  let d := update c .r13 (u.regs.rbp+24#64) (sitePC s.rip 50)
  have pc49 : c.rip+4#64 = sitePC s.rip 50 := rip_advance cc rfl
  have address : Ea.offset {base := some .rbp,disp := 24} c (sitePC s.rip 50) = u.regs.rbp+24#64 := by
    change u.regs.rbp+0#64+24#64 = _
    simp
  have four := lea cc .q .r13 _ 4 _ rfl rfl pc49 address rfl
  change Retires s.rip c [plain s.rip 175 4] d ∧ Cursor s.rip 50 d at four
  obtain ⟨rd,cd⟩ := four
  let e := logicUpdate d .d .r14 0 (sitePC s.rip 51)
  have pc50 : d.rip+3#64 = sitePC s.rip 51 := rip_advance cd rfl
  obtain ⟨re,ce⟩ := zeroReg cd .r14 3 rfl pc50 rfl
  have pc51 : e.rip+3#64 = sitePC s.rip 52 := rip_advance ce rfl
  obtain ⟨rf,cf⟩ := zeroReg ce .r15 3 rfl pc51 rfl
  refine ⟨logicUpdate e .d .r15 0 (sitePC s.rip 52),?_,?_,?_,rfl⟩
  · simpa only [capacityTrace,noHeader,tooSmall,if_false] using ra.trans (rb.trans (rc.trans (rd.trans (re.trans rf))))
  · simpa only [tooSmall,if_false] using cf
  · rw [if_neg tooSmall]
    rfl

end Discv5.ENRTextDecode.X86_64
