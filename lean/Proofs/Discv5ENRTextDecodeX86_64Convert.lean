import Proofs.Discv5ENRTextDecodeX86_64Class

namespace Discv5.ENRTextDecode.X86_64

open X86 Discv5.Baseline

private theorem base_value (byte : BitVec 8) (origin : Nat) (t : origin ≤ byte.toNat) :
    (Value.trunc .d (byte.zeroExtend 64 - BitVec.ofNat 64 origin)).toNat = byte.toNat-origin := by
  have b := byte.isLt
  have byteValue : (byte.zeroExtend 64).toNat = byte.toNat := by
    simp [BitVec.zeroExtend,BitVec.toNat_setWidth,Nat.mod_eq_of_lt (show byte.toNat < 2^64 by omega)]
  have originValue : (BitVec.ofNat 64 origin).toNat = origin := by
    rw [BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega)]
  have green : (BitVec.ofNat 64 origin).toNat ≤ (byte.zeroExtend 64).toNat := by
    rw [byteValue,originValue]
    exact t
  rw [low32,BitVec.toNat_sub_of_le green,byteValue,originValue,Nat.mod_eq_of_lt (by omega)]

theorem converted_value (byte : BitVec 8) (origin adjust : Nat) (t : origin ≤ byte.toNat)
    (adj : byte.toNat-origin+adjust < 64) :
    Value.trunc .d (Value.trunc .d (byte.zeroExtend 64 - BitVec.ofNat 64 origin) +
      BitVec.ofNat 64 adjust) = (BitVec.ofNat 6 (byte.toNat-origin+adjust)).zeroExtend 64 := by
  apply BitVec.eq_of_toNat_eq
  simp only [low32,BitVec.toNat_add,base_value byte origin t,BitVec.toNat_ofNat,
    BitVec.zeroExtend,BitVec.toNat_setWidth]
  rw [Nat.mod_eq_of_lt (show adjust < 2^64 by omega),Nat.mod_eq_of_lt (show byte.toNat-origin+adjust < 2^64 by omega),
    Nat.mod_eq_of_lt (show byte.toNat-origin+adjust < 2^32 by omega),
    Nat.mod_eq_of_lt (show byte.toNat-origin+adjust < 2^6 by omega),
    Nat.mod_eq_of_lt (show byte.toNat-origin+adjust < 2^64 by omega)]

structure AdjustedSite (i mid adjust branch success failure : Fin 119) (origin bound extra : Nat) (disp : Address) : Prop where
  lea : instructionAt i = ⟨.lea .d .r8 {base := some .rdx,disp := -(BitVec.ofNat 64 origin)},4⟩
  cmp : instructionAt mid = ⟨.bin .cmp .d (.reg .r8) (.imm (BitVec.ofNat 64 bound)),4⟩
  adjusted : instructionAt adjust = ⟨.lea .d .r8 {base := some .r8,disp := BitVec.ofNat 64 extra},4⟩
  jump : instructionAt branch = ⟨.jcc .b disp,2⟩
  leaNext : offsets[i.val]! + 4 = offsets[mid.val]!
  cmpNext : offsets[mid.val]! + 4 = offsets[adjust.val]!
  adjNext : offsets[adjust.val]! + 4 = offsets[branch.val]!
  jumpNext : offsets[branch.val]! + 2 = offsets[failure.val]!
  target : BitVec.ofNat 64 offsets[branch.val]! + 2#64 + disp = BitVec.ofNat 64 offsets[success.val]!

set_option maxHeartbeats 2000000 in
theorem check_adjusted {s u : Cpu} {i mid adj br yes no : Fin 119} (entry : Entry s) (start : Cursor s.rip i u)
    (byte : BitVec 8) (data : u.regs.rdx = byte.zeroExtend 64)
    (origin bound extra : Nat) (originSmall : origin ≤ 255) (boundSmall : bound ≤ 255)
    (disp : Address) (block : AdjustedSite i mid adj br yes no origin bound extra disp) :
    let value := Value.trunc .d (byte.zeroExtend 64 - BitVec.ofNat 64 origin)
    ∃ t, Retires s.rip u [plain s.rip offsets[i.val]! 4, plain s.rip offsets[mid.val]! 4,
      plain s.rip offsets[adj.val]! 4, plain s.rip offsets[br.val]! 2] t ∧
      Cursor s.rip (if origin ≤ byte.toNat ∧ byte.toNat < origin+bound then yes else no) t ∧
      ClassFrame u t ∧ t.regs.r8 = Value.trunc .d (value + BitVec.ofNat 64 extra) := by
  intro value
  let a := update u .r8 value (sitePC s.rip mid)
  have leaPC : u.rip + 4#64 = sitePC s.rip mid := by
    have h := rip_advance start (next:=mid) (by rw [block.lea]; exact block.leaNext)
    rwa [block.lea] at h
  have leaEA : Ea.offset {base := some .rdx,disp := -(BitVec.ofNat 64 origin)} u (sitePC s.rip mid) =
      byte.zeroExtend 64 - BitVec.ofNat 64 origin := by
    simp [Ea.offset,Regs.get,data,BitVec.sub_eq_add_neg]
  have first := lea start .d .r8 _ 4 _ block.lea rfl leaPC leaEA rfl
  change Retires s.rip u [plain s.rip offsets[i.val]! 4] a ∧ Cursor s.rip mid a at first
  obtain ⟨ra,ca⟩ := first
  let b := {(advance a (sitePC s.rip adj)) with
    flags := Flags.sub .d (a.getReg .d .r8) (Value.trunc .d (BitVec.ofNat 64 bound)) a.flags}
  have cmpPC : a.rip + 4#64 = sitePC s.rip adj := by
    have h := rip_advance ca (next:=adj) (by rw [block.cmp]; exact block.cmpNext)
    rwa [block.cmp] at h
  obtain ⟨rb,cb⟩ := compareImm ca .d .r8 (BitVec.ofNat 64 bound) 4 block.cmp cmpPC
  have adjPC : b.rip+4#64 = sitePC s.rip br := by
    have h := rip_advance cb (next:=br) (by rw [block.adjusted]; exact block.adjNext)
    rwa [block.adjusted] at h
  have adjEA : Ea.offset {base := some .r8,disp := BitVec.ofNat 64 extra} b (sitePC s.rip br) =
      value + BitVec.ofNat 64 extra := by
    change value + 0#64 + BitVec.ofNat 64 extra = _
    simp
  have third := lea cb .d .r8 _ 4 _ block.adjusted rfl adjPC adjEA rfl
  let c := update b .r8 (Value.trunc .d (value + BitVec.ofNat 64 extra)) (sitePC s.rip br)
  change Retires s.rip b [plain s.rip offsets[adj.val]! 4] c ∧ Cursor s.rip br c at third
  obtain ⟨rc,cc⟩ := third
  have jmpPC : c.rip + 2#64 = sitePC s.rip no := by
    have h := rip_advance cc (next:=no) (by rw [block.jump]; exact block.jumpNext)
    rwa [block.jump] at h
  have cf : Cc.eval .b c.flags = decide (origin ≤ byte.toNat ∧ byte.toNat < origin+bound) := by
    change decide (Value.uval .d (Value.trunc .d value) <
      Value.uval .d (Value.trunc .d (BitVec.ofNat 64 bound))) = _
    simp only [Value.uval,low32,Nat.mod_mod,value,BitVec.toNat_ofNat]
    rw [Nat.mod_eq_of_lt (show bound < 2^64 by omega),Nat.mod_eq_of_lt (show bound < 2^32 by omega)]
    apply Bool.eq_iff_iff.mpr
    simp only [decide_eq_true_eq]
    exact offset_under byte origin bound originSmall boundSmall
  obtain ⟨rd,cd⟩ := branch cc .b disp 2 block.jump (relative_target cc 2 disp block.target) jmpPC
    (siteCanonical entry yes) _ cf
  refine ⟨_,ra.trans (rb.trans (rc.trans rd)),?_,⟨rfl,rfl⟩,rfl⟩
  by_cases h : origin ≤ byte.toNat ∧ byte.toNat < origin+bound
  · simpa only [h,if_pos,decide_true] using cd
  · simpa only [h,if_neg,decide_false] using cd

private theorem convertUpper : RangeSite 57 58 59 72 60 65 26 45 := by
  constructor <;> decide +kernel

private theorem convertLower : AdjustedSite 60 61 62 63 72 64 97 26 26 31 := by
  constructor <;> decide +kernel

private theorem convertDigit : AdjustedSite 64 65 66 67 72 68 48 10 52 17 := by
  constructor <;> decide +kernel

private theorem convertDash : EqualSite 69 70 72 71 45 6 := by
  constructor <;> decide +kernel

def convertTrace (base : Address) (b : BitVec 8) : List Access :=
  [plain base 199 4,plain base 203 4,plain base 207 2] ++ if upper b then [] else
  [plain base 209 4,plain base 213 4,plain base 217 4,plain base 221 2] ++ if lower b then [] else
  [plain base 223 4,plain base 227 4,plain base 231 4,plain base 235 2] ++ if digit b then [] else
  [plain base 237 6,plain base 243 3,plain base 246 2] ++ if b = 45#8 then [] else [plain base 248 6]

private theorem idempotent (x : Address) : Value.trunc .d (Value.trunc .d x) = Value.trunc .d x := by
  unfold Value.trunc
  rw [BitVec.and_assoc,BitVec.and_self]

set_option maxHeartbeats 3000000 in
theorem convert_class {s u : Cpu} (entry : Entry s) (start : Cursor s.rip 57 u)
    (byte : BitVec 8) (data : u.regs.rdx = byte.zeroExtend 64)
    (sextet : BitVec 6) (accepted : alphabet byte = some sextet) :
    ∃ t, Retires s.rip u (convertTrace s.rip byte) t ∧
      Cursor s.rip 72 t ∧ ClassFrame u t ∧ t.regs.r8 = sextet.zeroExtend 64 := by
  have upperRange : (65 ≤ byte.toNat ∧ byte.toNat < 65+26) ↔ upper byte := by unfold upper; omega
  have lowerRange : (97 ≤ byte.toNat ∧ byte.toNat < 97+26) ↔ lower byte := by unfold lower; omega
  have digitRange : (48 ≤ byte.toNat ∧ byte.toNat < 48+10) ↔ digit byte := by unfold digit; omega
  obtain ⟨a,ra,ca,fa,va⟩ := check_range entry start byte data 65 26 (by decide) (by decide) 45 convertUpper
  simp only [upperRange] at ca
  by_cases hu : upper byte
  · rw [if_pos hu] at ca
    have active := upperRange.mpr hu
    simp only [alphabet,hu,if_true,Option.some.injEq] at accepted
    have value := converted_value byte 65 0 active.1 (by omega)
    simp only [Nat.add_zero,BitVec.add_zero,idempotent] at value
    refine ⟨a,?_,ca,fa,va.trans (value.trans (congrArg (BitVec.zeroExtend 64) accepted))⟩
    simpa only [convertTrace,hu,if_true,List.append_nil] using ra
  rw [if_neg hu] at ca
  obtain ⟨b,rb,cb,fb,vb⟩ := check_adjusted entry ca byte (fa.byte.trans data) 97 26 26
    (by decide) (by decide) 31 convertLower
  simp only [lowerRange] at cb
  by_cases hl : lower byte
  · rw [if_pos hl] at cb
    have active := lowerRange.mpr hl
    simp only [alphabet,hu,hl,if_false,if_true,Option.some.injEq] at accepted
    have value := converted_value byte 97 26 active.1 (by omega)
    refine ⟨b,?_,cb,fa.trans fb,vb.trans (value.trans (congrArg (BitVec.zeroExtend 64) accepted))⟩
    simpa only [convertTrace,hu,hl,if_false,if_true,List.append_nil] using ra.trans rb
  rw [if_neg hl] at cb
  have fab := fa.trans fb
  obtain ⟨c,rc,cc,fc,vc⟩ := check_adjusted entry cb byte (fab.byte.trans data) 48 10 52
    (by decide) (by decide) 17 convertDigit
  simp only [digitRange] at cc
  by_cases hd : digit byte
  · rw [if_pos hd] at cc
    have active := digitRange.mpr hd
    simp only [alphabet,hu,hl,hd,if_false,if_true,Option.some.injEq] at accepted
    have value := converted_value byte 48 52 active.1 (by omega)
    refine ⟨c,?_,cc,fab.trans fc,vc.trans (value.trans (congrArg (BitVec.zeroExtend 64) accepted))⟩
    simpa only [convertTrace,hu,hl,hd,if_false,if_true,List.append_nil] using ra.trans (rb.trans rc)
  rw [if_neg hd] at cc
  let d := update c .r8 62 (sitePC s.rip 69)
  have pc68 : c.rip+6#64 = sitePC s.rip 69 := rip_advance cc rfl
  have four := moveImm cc .d .r8 62 6 rfl pc68 rfl
  change Retires s.rip c [plain s.rip 237 6] d ∧ Cursor s.rip 69 d at four
  obtain ⟨rd,cd⟩ := four
  have fad := (fab.trans fc).trans (show ClassFrame c d from ⟨rfl,rfl⟩)
  obtain ⟨e,re,ce,fe,ve⟩ := check_equal entry cd byte (fad.byte.trans data) 45#8 6 convertDash
  have fae := fad.trans fe
  by_cases dash : byte = 45#8
  · rw [if_pos dash] at ce
    have computed : alphabet byte = some 62 := by rw [dash]; rfl
    have sextetEq := Option.some.inj (computed.symm.trans accepted)
    refine ⟨e,?_,ce,fae,?_⟩
    · simpa only [convertTrace,hu,hl,hd,dash,if_false,if_true,List.append_nil] using
        ra.trans (rb.trans (rc.trans (rd.trans re)))
    · rw [← sextetEq]
      exact ve
  rw [if_neg dash] at ce
  have under : byte = 95#8 := by
    by_cases h : byte = 95#8
    · exact h
    · simp [alphabet,hu,hl,hd,dash,h] at accepted
  have computed : alphabet byte = some 63 := by rw [under]; rfl
  have sextetEq := Option.some.inj (computed.symm.trans accepted)
  let f := update e .r8 63 (sitePC s.rip 72)
  have pc71 : e.rip+6#64 = sitePC s.rip 72 := rip_advance ce rfl
  have six := moveImm ce .d .r8 63 6 rfl pc71 rfl
  change Retires s.rip e [plain s.rip 248 6] f ∧ Cursor s.rip 72 f at six
  obtain ⟨rf,cf⟩ := six
  exact ⟨f,by simpa only [convertTrace,hu,hl,hd,dash,if_false] using ra.trans (rb.trans (rc.trans (rd.trans (re.trans rf)))),
    cf,fae.trans ⟨rfl,rfl⟩,by rw [← sextetEq]; rfl⟩

end Discv5.ENRTextDecode.X86_64
