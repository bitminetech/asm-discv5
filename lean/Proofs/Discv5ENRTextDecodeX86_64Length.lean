import Proofs.Discv5ENRTextDecodeX86_64Validate

namespace Discv5.ENRTextDecode.X86_64

open X86 Discv5.Baseline

def lengthTrace (base : Address) (n : Nat) : List Access :=
  [plain base 55 4,plain base 59 4,plain base 63 3,plain base 66 4,plain base 70 4,plain base 74 6] ++
    if n % 4 = 1 then [] else [plain base 80 2]

private theorem compare_full (x y : Address) (f : Flags) :
    Cc.eval .e (Flags.sub .q x y f) = decide (x = y) := by
  change Value.isZero .q (Flags.subResult .q x y) = _
  apply Bool.eq_iff_iff.mpr
  simp only [Value.isZero,Flags.subResult,trunc_full,beq_iff_eq,decide_eq_true_eq]
  constructor
  · intro h
    have h' := congrArg (· + y) h
    change x - y + y = 0#64 + y at h'
    rwa [BitVec.sub_add_cancel,BitVec.zero_add] at h'
  · rintro rfl
    exact BitVec.sub_self _

set_option maxHeartbeats 2000000 in
theorem prepare_validation {s u : Cpu} (entry : Entry s) (start : Cursor s.rip 16 u)
    (enough : 4 ≤ u.regs.r12.toNat) :
    let n := u.regs.r12.toNat-4
    ∃ t, Retires s.rip u (lengthTrace s.rip n) t ∧
      Cursor s.rip (if n % 4 = 1 then 89 else 23) t ∧
      t.regs = (((u.regs.set .rbx (u.regs.rbx+4#64)).set .r12 (u.regs.r12-4#64)).set .rcx
        (if n % 4 = 1 then 1 else 0)) ∧ t.mem = u.mem := by
  intro n
  let p := u.regs.rbx + 4#64
  let v := u.regs.r12 - 4#64
  let a := updateFlags u .rbx p (Flags.add .q u.regs.rbx 4 u.flags) (sitePC s.rip 17)
  have pc16 : u.rip + 4#64 = sitePC s.rip 17 := rip_advance start rfl
  obtain ⟨ra,ca⟩ := addImm start .rbx 4 4 rfl pc16 rfl
  let b := updateFlags a .r12 v (Flags.sub .q a.regs.r12 4 a.flags) (sitePC s.rip 18)
  have pc17 : a.rip + 4#64 = sitePC s.rip 18 := rip_advance ca rfl
  obtain ⟨rb,cb⟩ := subImm ca .r12 4 4 rfl pc17 rfl
  let c := update b .rcx v (sitePC s.rip 19)
  have pc18 : b.rip + 3#64 = sitePC s.rip 19 := rip_advance cb rfl
  have move := moveReg cb .q .rcx .r12 3 rfl pc18 rfl
  simp only [full_view,get_full,Regs.get] at move
  change Retires s.rip b [plain s.rip 63 3] c ∧ Cursor s.rip 19 c at move
  obtain ⟨rc,cc⟩ := move
  let d := logicUpdate c .q .rcx (v &&& 3#64) (sitePC s.rip 20)
  have pc19 : c.rip + 4#64 = sitePC s.rip 20 := rip_advance cc rfl
  obtain ⟨rd,cd⟩ := andImm cc .rcx 3 4 rfl pc19 rfl
  let e := {(advance d (sitePC s.rip 21)) with flags := Flags.sub .q (d.getReg .q .rcx) (Value.trunc .q 1) d.flags}
  have pc20 : d.rip + 4#64 = sitePC s.rip 21 := rip_advance cd rfl
  obtain ⟨re,ce⟩ := compareImm cd .q .rcx 1 4 rfl pc20
  have len : v.toNat = n := BitVec.toNat_sub_of_le enough
  have mask : (v &&& 3#64).toNat = n % 4 := by
    rw [BitVec.toNat_and,len]
    exact Nat.and_two_pow_sub_one_eq_mod _ 2
  have eqMasked : (v &&& 3#64) = 1#64 ↔ n % 4 = 1 := by
    rw [← BitVec.toNat_inj,mask]
    rfl
  have decision : Cc.eval .e (Flags.sub .q (d.getReg .q .rcx) (Value.trunc .q 1) d.flags) =
      decide (n % 4 = 1) := by
    rw [get_full,trunc_full,compare_full]
    exact Bool.eq_iff_iff.mpr (by simp only [decide_eq_true_eq]; exact eqMasked)
  have pc21 := rip_advance ce (next:=22) rfl
  obtain ⟨rf,cf⟩ := branch ce .e 234 6 rfl (relative_target ce 6 234 (next:=89) rfl) pc21
    (siteCanonical entry 89) _ decision
  by_cases invalid : n % 4 = 1
  · simp only [invalid,decide_true,if_true] at cf rf
    refine ⟨advance e (sitePC s.rip 89),?_,?_,?_,rfl⟩
    · simpa only [lengthTrace,invalid,if_true,List.append_nil] using
        ra.trans (rb.trans (rc.trans (rd.trans (re.trans rf))))
    · simpa only [invalid,if_true] using cf
    · change ((u.regs.set .rbx p).set .r12 v |>.set .rcx (v &&& 3#64)) =
        ((u.regs.set .rbx p).set .r12 v |>.set .rcx (if n % 4 = 1 then 1 else 0))
      rw [eqMasked.mpr invalid,if_pos invalid]
      rfl
  · simp only [invalid,decide_false,Bool.false_eq_true,if_false] at cf rf
    have pc22 := rip_advance cf (next:=23) rfl
    obtain ⟨rg,cg⟩ := zeroReg cf .rcx 2 rfl pc22 rfl
    refine ⟨logicUpdate (advance e (sitePC s.rip 22)) .d .rcx 0 (sitePC s.rip 23),?_,?_,?_,rfl⟩
    · simpa only [lengthTrace,invalid,if_false] using
        ra.trans (rb.trans (rc.trans (rd.trans (re.trans (rf.trans rg)))))
    · simpa only [invalid,if_false] using cg
    · rw [if_neg invalid]
      rfl

end Discv5.ENRTextDecode.X86_64
