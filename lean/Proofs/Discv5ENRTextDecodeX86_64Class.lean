import Proofs.Discv5ENRTextDecodeX86_64Ingress

namespace Discv5.ENRTextDecode.X86_64

open X86 Discv5.Baseline

theorem low32 (x : Address) :
    (Value.trunc .d x).toNat = x.toNat % 2^32 := by
  change (x &&& 4294967295#64).toNat = _
  rw [BitVec.toNat_and]
  exact Nat.and_two_pow_sub_one_eq_mod x.toNat 32

theorem offset_under (byte : BitVec 8) (origin bound : Nat)
    (originSmall : origin ≤ 255) (boundSmall : bound ≤ 255) :
    ((byte.zeroExtend 64) - BitVec.ofNat 64 origin).toNat % 2^32 < bound ↔
      origin ≤ byte.toNat ∧ byte.toNat < origin+bound := by
  have byteSmall := byte.isLt
  change byte.toNat < 256 at byteSmall
  have wn : (byte.zeroExtend 64).toNat = byte.toNat := by
    simp [BitVec.zeroExtend,BitVec.toNat_setWidth,Nat.mod_eq_of_lt (show byte.toNat < 2^64 by omega)]
  rw [BitVec.toNat_sub,wn,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (show origin < 2^64 by omega)]
  rw [Nat.mod_mod_of_dvd _ (by decide : 2^32 ∣ 2^64)]
  omega

structure ClassFrame (s t : Cpu) : Prop where
  memory : t.mem = s.mem
  registers : t.regs = s.regs.set .r8 t.regs.r8

theorem ClassFrame.trans {s t u : Cpu} (ab : ClassFrame s t) (bc : ClassFrame t u) :
    ClassFrame s u := by
  refine ⟨bc.memory.trans ab.memory,?_⟩
  rw [bc.registers,ab.registers]
  rfl

structure RangeSite (i mid branch success failure : Fin 97) (origin bound : Nat) (disp : Address) : Prop where
  lea : instructionAt i = ⟨.lea .d .r8 {base := some .rdx,disp := -(BitVec.ofNat 64 origin)},4⟩
  cmp : instructionAt mid = ⟨.bin .cmp .d (.reg .r8) (.imm (BitVec.ofNat 64 bound)),4⟩
  jump : instructionAt branch = ⟨.jcc .b disp,2⟩
  leaNext : offsets[i.val]! + 4 = offsets[mid.val]!
  cmpNext : offsets[mid.val]! + 4 = offsets[branch.val]!
  jumpNext : offsets[branch.val]! + 2 = offsets[failure.val]!
  target : BitVec.ofNat 64 offsets[branch.val]! + 2#64 + disp = BitVec.ofNat 64 offsets[success.val]!

theorem check_range {s u : Cpu} {i mid br yes no : Fin 97} (entry : Entry s) (start : Cursor s.rip i u)
    (byte : BitVec 8) (data : u.regs.rdx = byte.zeroExtend 64)
    (origin bound : Nat) (originSmall : origin ≤ 255) (boundSmall : bound ≤ 255)
    (disp : Address) (block : RangeSite i mid br yes no origin bound disp) :
    ∃ t, Retires s.rip u [plain s.rip offsets[i.val]! 4, plain s.rip offsets[mid.val]! 4,
      plain s.rip offsets[br.val]! 2] t ∧
      Cursor s.rip (if origin ≤ byte.toNat ∧ byte.toNat < origin+bound then yes else no) t ∧
      ClassFrame u t ∧ t.regs.r8 = Value.trunc .d (byte.zeroExtend 64 - BitVec.ofNat 64 origin) := by
  let value := Value.trunc .d (byte.zeroExtend 64 - BitVec.ofNat 64 origin)
  let a := update u .r8 value (sitePC s.rip mid)
  have leaPC : u.rip + 4#64 = sitePC s.rip mid := by
    have h := rip_advance start (next:=mid) (by rw [block.lea]; exact block.leaNext)
    rwa [block.lea] at h
  have leaEA : Ea.offset {base := some .rdx, disp := -(BitVec.ofNat 64 origin)} u (sitePC s.rip mid) =
      byte.zeroExtend 64 - BitVec.ofNat 64 origin := by
    simp [Ea.offset,Regs.get,data,BitVec.sub_eq_add_neg]
  have first := lea start .d .r8 _ 4 _ block.lea rfl leaPC leaEA rfl
  change Retires s.rip u [plain s.rip offsets[i.val]! 4] a ∧ Cursor s.rip mid a at first
  obtain ⟨ra,ca⟩ := first
  let b := {(advance a (sitePC s.rip br)) with
    flags := Flags.sub .d (a.getReg .d .r8) (Value.trunc .d (BitVec.ofNat 64 bound)) a.flags}
  have cmpPC : a.rip + 4#64 = sitePC s.rip br := by
    have h := rip_advance ca (next:=br) (by rw [block.cmp]; exact block.cmpNext)
    rwa [block.cmp] at h
  obtain ⟨rb,cb⟩ := compareImm ca .d .r8 (BitVec.ofNat 64 bound) 4 block.cmp cmpPC
  have jmpPC : b.rip + 2#64 = sitePC s.rip no := by
    have h := rip_advance cb (next:=no) (by rw [block.jump]; exact block.jumpNext)
    rwa [block.jump] at h
  have cf : Cc.eval .b b.flags = decide (origin ≤ byte.toNat ∧ byte.toNat < origin+bound) := by
    change decide (Value.uval .d (Value.trunc .d value) <
      Value.uval .d (Value.trunc .d (BitVec.ofNat 64 bound))) = _
    simp only [Value.uval,low32,Nat.mod_mod,value,BitVec.toNat_ofNat]
    rw [Nat.mod_eq_of_lt (show bound < 2^64 by omega),
      Nat.mod_eq_of_lt (show bound < 2^32 by omega)]
    exact Bool.eq_iff_iff.mpr (by simp only [decide_eq_true_eq]; exact offset_under byte origin bound originSmall boundSmall)
  obtain ⟨rc,cc⟩ := branch cb .b disp 2 block.jump (relative_target cb 2 disp block.target) jmpPC
    (siteCanonical entry yes) _ cf
  refine ⟨_, ra.trans (rb.trans rc),?_,⟨rfl,rfl⟩,rfl⟩
  by_cases h : origin ≤ byte.toNat ∧ byte.toNat < origin+bound
  · simpa only [h,if_pos,decide_true] using cc
  · simpa only [h,if_neg,decide_false] using cc

private theorem compare_byte (byte expected : BitVec 8) (flags : Flags) :
    Cc.eval .e (Flags.sub .d (Value.trunc .d (byte.zeroExtend 64))
      (Value.trunc .d (expected.zeroExtend 64)) flags) = decide (byte = expected) := by
  change Value.isZero .d (Flags.subResult .d (Value.trunc .d (byte.zeroExtend 64))
    (Value.trunc .d (expected.zeroExtend 64))) = _
  apply Bool.eq_iff_iff.mpr
  simp only [Value.isZero,Flags.subResult,beq_iff_eq,decide_eq_true_eq,← BitVec.toNat_inj,
    low32,BitVec.toNat_sub,BitVec.zeroExtend,BitVec.toNat_setWidth,Nat.mod_mod]
  have a := byte.isLt
  have b := expected.isLt
  change byte.toNat < 256 at a
  change expected.toNat < 256 at b
  rw [Nat.mod_eq_of_lt (show byte.toNat < 2^64 by omega),
    Nat.mod_eq_of_lt (show expected.toNat < 2^64 by omega),
    Nat.mod_eq_of_lt (show byte.toNat < 2^32 by omega),
    Nat.mod_eq_of_lt (show expected.toNat < 2^32 by omega)]
  rw [Nat.mod_mod_of_dvd _ (by decide : 2^32 ∣ 2^64)]
  change (2^64-expected.toNat+byte.toNat) % 2^32 = 0 ↔ byte.toNat = expected.toNat
  omega

structure EqualSite (i br yes no : Fin 97) (expected : BitVec 8) (disp : Address) : Prop where
  cmp : instructionAt i = ⟨.bin .cmp .d (.reg .rdx) (.imm (expected.zeroExtend 64)),3⟩
  jump : instructionAt br = ⟨.jcc .e disp,2⟩
  cmpNext : offsets[i.val]! + 3 = offsets[br.val]!
  jumpNext : offsets[br.val]! + 2 = offsets[no.val]!
  target : BitVec.ofNat 64 offsets[br.val]! + 2#64 + disp = BitVec.ofNat 64 offsets[yes.val]!

theorem check_equal {s u : Cpu} {i br yes no : Fin 97} (entry : Entry s) (start : Cursor s.rip i u)
    (byte : BitVec 8) (data : u.regs.rdx = byte.zeroExtend 64)
    (expected : BitVec 8) (disp : Address) (block : EqualSite i br yes no expected disp) :
    ∃ t, Retires s.rip u [plain s.rip offsets[i.val]! 3, plain s.rip offsets[br.val]! 2] t ∧
      Cursor s.rip (if byte = expected then yes else no) t ∧ ClassFrame u t ∧ t.regs.r8 = u.regs.r8 := by
  have cmpPC : u.rip + 3#64 = sitePC s.rip br := by
    have h := rip_advance start (next:=br) (by rw [block.cmp]; exact block.cmpNext)
    rwa [block.cmp] at h
  obtain ⟨ra,ca⟩ := compareImm start .d .rdx (expected.zeroExtend 64) 3 block.cmp cmpPC
  have jumpPC := rip_advance ca (next:=no) (by rw [block.jump]; exact block.jumpNext)
  rw [block.jump] at jumpPC
  have cc : Cc.eval .e (Flags.sub .d (u.getReg .d .rdx) (Value.trunc .d (expected.zeroExtend 64)) u.flags)
      = decide (byte = expected) := by
    change Cc.eval .e (Flags.sub .d (Value.trunc .d u.regs.rdx) (Value.trunc .d (expected.zeroExtend 64)) u.flags) = _
    rw [data]
    exact compare_byte _ _ _
  obtain ⟨rb,cb⟩ := branch ca .e disp 2 block.jump (relative_target ca 2 disp block.target) jumpPC
    (siteCanonical entry yes) _ cc
  refine ⟨_,ra.trans rb,?_,⟨rfl,rfl⟩,rfl⟩
  by_cases h : byte = expected
  · simpa only [h,if_pos,decide_true] using cb
  · simpa only [h,if_neg,decide_false] using cb

theorem ClassFrame.byte {s t : Cpu} (h : ClassFrame s t) : t.regs.rdx = s.regs.rdx := by
  rw [h.registers]
  rfl

private theorem acceptUpper : RangeSite 27 28 29 23 30 65 26 (-22) := by
  constructor <;> decide +kernel

private theorem acceptLower : RangeSite 30 31 32 23 33 97 26 (-32) := by
  constructor <;> decide +kernel

private theorem acceptDigit : RangeSite 33 34 35 23 36 48 10 (-42) := by
  constructor <;> decide +kernel

private theorem acceptDash : EqualSite 36 37 23 38 45 (-47) := by
  constructor <;> decide +kernel

private theorem acceptUnderscore : EqualSite 38 39 23 40 95 (-52) := by
  constructor <;> decide +kernel

def classTrace (base : Address) (b : BitVec 8) : List Access :=
  [plain base 94 4, plain base 98 4, plain base 102 2] ++ if upper b then [] else
  [plain base 104 4, plain base 108 4, plain base 112 2] ++ if lower b then [] else
  [plain base 114 4, plain base 118 4, plain base 122 2] ++ if digit b then [] else
  [plain base 124 3, plain base 127 2] ++ if b = 45#8 then [] else
  [plain base 129 3, plain base 132 2] ++ if b = 95#8 then [] else [plain base 134 5]

set_option maxHeartbeats 2000000 in
theorem validate_class {s u : Cpu} (entry : Entry s) (start : Cursor s.rip 27 u)
    (byte : BitVec 8) (data : u.regs.rdx = byte.zeroExtend 64) :
    ∃ t, Retires s.rip u (classTrace s.rip byte) t ∧
      Cursor s.rip (if (alphabet byte).isSome then 23 else 89) t ∧ ClassFrame u t := by
  have upperRange : (65 ≤ byte.toNat ∧ byte.toNat < 65+26) ↔ upper byte := by unfold upper; omega
  have lowerRange : (97 ≤ byte.toNat ∧ byte.toNat < 97+26) ↔ lower byte := by unfold lower; omega
  have digitRange : (48 ≤ byte.toNat ∧ byte.toNat < 48+10) ↔ digit byte := by unfold digit; omega
  obtain ⟨a,ra,ca,fa,_⟩ := check_range entry start byte data 65 26 (by decide) (by decide) (-22) acceptUpper
  simp only [upperRange] at ca
  by_cases hu : upper byte
  · rw [if_pos hu] at ca
    refine ⟨a,?_,?_,fa⟩
    · simpa [classTrace,hu] using ra
    · simpa [alphabet,hu] using ca
  rw [if_neg hu] at ca
  obtain ⟨b,rb,cb,fb,_⟩ := check_range entry ca byte (fa.byte.trans data) 97 26 (by decide) (by decide) (-32) acceptLower
  simp only [lowerRange] at cb
  by_cases hl : lower byte
  · rw [if_pos hl] at cb
    refine ⟨b,?_,?_,fa.trans fb⟩
    · simpa [classTrace,hu,hl] using ra.trans rb
    · simpa [alphabet,hu,hl] using cb
  rw [if_neg hl] at cb
  have fab := fa.trans fb
  obtain ⟨c,rc,cc,fc,_⟩ := check_range entry cb byte (fab.byte.trans data) 48 10 (by decide) (by decide) (-42) acceptDigit
  simp only [digitRange] at cc
  by_cases hd : digit byte
  · rw [if_pos hd] at cc
    refine ⟨c,?_,?_,fab.trans fc⟩
    · simpa [classTrace,hu,hl,hd] using ra.trans (rb.trans rc)
    · simpa [alphabet,hu,hl,hd] using cc
  rw [if_neg hd] at cc
  have fac := fab.trans fc
  obtain ⟨d,rd,cd,fd,_⟩ := check_equal entry cc byte (fac.byte.trans data) 45#8 (-47) acceptDash
  by_cases dash : byte = 45#8
  · rw [if_pos dash] at cd
    refine ⟨d,?_,?_,fac.trans fd⟩
    · simpa [classTrace,hu,hl,hd,dash] using ra.trans (rb.trans (rc.trans rd))
    · simpa [alphabet,hu,hl,hd,dash] using cd
  rw [if_neg dash] at cd
  have fad := fac.trans fd
  obtain ⟨e,re,ce,fe,_⟩ := check_equal entry cd byte (fad.byte.trans data) 95#8 (-52) acceptUnderscore
  by_cases under : byte = 95#8
  · rw [if_pos under] at ce
    refine ⟨e,?_,?_,fad.trans fe⟩
    · simpa [classTrace,hu,hl,hd,dash,under] using ra.trans (rb.trans (rc.trans (rd.trans re)))
    · simpa [alphabet,hu,hl,hd,dash,under] using ce
  rw [if_neg under] at ce
  have pc : e.rip + 5#64 + 175#64 = sitePC s.rip 89 := relative_target ce 5 175 (by decide +kernel)
  obtain ⟨rf,cf⟩ := jmp ce 175 5 rfl pc (siteCanonical entry 89)
  have ff : ClassFrame e (advance e (sitePC s.rip 89)) := ⟨rfl,rfl⟩
  refine ⟨_,?_,?_,(fad.trans fe).trans ff⟩
  · simpa [classTrace,hu,hl,hd,dash,under] using ra.trans (rb.trans (rc.trans (rd.trans (re.trans rf))))
  · simpa [alphabet,hu,hl,hd,dash,under] using cf

end Discv5.ENRTextDecode.X86_64
