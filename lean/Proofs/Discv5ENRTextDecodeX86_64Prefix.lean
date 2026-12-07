import Proofs.Discv5ENRTextDecodeX86_64Ingress

namespace Discv5.ENRTextDecode.X86_64

open X86 Discv5.Baseline

def prefixAddress (u : Cpu) : Address := u.regs.rdi + u.mem.readN (u.regs.rdi + 8#64) 8
def prefixMatches (u : Cpu) : Bool := decide ((u.mem.readN (prefixAddress u) 4).truncate 32 = 980577893#32)
def prefixTrace (base : Address) (u : Cpu) : List Access :=
  [reading base 36 4 (u.regs.rdi+8#64) 8, plain base 40 3,
    reading base 43 6 (prefixAddress u) 4, plain base 49 6]

private theorem dword_view (x : Address) :
    (Value.trunc .d x).toNat = x.toNat % 2^32 := by
  change (x &&& 4294967295#64).toNat = _
  rw [BitVec.toNat_and]
  exact Nat.and_two_pow_sub_one_eq_mod x.toNat 32

private theorem compare_prefix (x : Address) (flags : Flags) :
    Cc.eval .ne (Flags.sub .d x 980577893#64 flags) = !(decide (x.truncate 32 = 980577893#32)) := by
  change (!Value.isZero .d (Flags.subResult .d x 980577893#64)) = _
  apply congrArg Bool.not
  apply Bool.eq_iff_iff.mpr
  simp only [Value.isZero,Flags.subResult,beq_iff_eq,decide_eq_true_eq,← BitVec.toNat_inj,
    dword_view,Nat.mod_mod,BitVec.toNat_sub,BitVec.truncate,BitVec.toNat_setWidth,BitVec.toNat_ofNat]
  rw [Nat.mod_mod_of_dvd _ (by decide : 2^32 ∣ 2^64)]
  change (2^64 - 980577893 + x.toNat) % 2^32 = 0 ↔ x.toNat % 2^32 = 980577893
  have xRange := x.isLt
  omega

private theorem append_pair {m n : Nat} {a c : BitVec m} {b d : BitVec n} :
    a ++ b = c ++ d ↔ a = c ∧ b = d := by
  constructor
  · intro h
    exact ⟨by simpa only [BitVec.extractLsb'_append_eq_left] using congrArg (fun w => w.extractLsb' n m) h,
      by simpa only [BitVec.extractLsb'_append_eq_right] using congrArg (fun w => w.extractLsb' 0 n) h⟩
  · intro h
    rw [h.1,h.2]

theorem prefix_words (m : Mem) (p : Address) :
    ((m.readN p 4).truncate 32 = 980577893#32) ↔
      m.read p = 101#8 ∧ m.read (p+1#64) = 110#8 ∧
      m.read (p+1#64+1#64) = 114#8 ∧ m.read (p+1#64+1#64+1#64) = 58#8 := by
  simp only [Mem.readN]
  generalize m.read p = a
  generalize m.read (p+1#64) = b
  generalize m.read (p+1#64+1#64) = c
  generalize m.read (p+1#64+1#64+1#64) = d
  change (((((0#64 <<< (8:Nat) ||| d.setWidth 64) <<< (8:Nat) |||
    c.setWidth 64) <<< (8:Nat) ||| b.setWidth 64) <<< (8:Nat) |||
    a.setWidth 64).setWidth 32 = 980577893#32) ↔ _
  simp only [BitVec.zero_shiftLeft,BitVec.zero_or,← BitVec.setWidth_append_eq_shiftLeft_setWidth_or,
    BitVec.setWidth_setWidth_of_le _ (by decide : 32 ≤ 64),BitVec.setWidth_eq]
  change d ++ c ++ b ++ a = 58#8 ++ 114#8 ++ 110#8 ++ 101#8 ↔ _
  simp only [append_pair,and_comm,and_left_comm]

theorem payload_of_bad_prefix (s : Cpu) (enough : 4 ≤ (count s).toNat)
    (bad : prefixMatches s = false) : payload (inputBytes s) = none := by
  have n : (count s).toNat = (count s).toNat-4+1+1+1+1 := by omega
  have neg : (s.mem.readN (textStart s) 4).truncate 32 ≠ 980577893#32 := by
    exact decide_eq_false_iff_not.mp bad
  have mismatch := fun h => neg ((prefix_words s.mem (textStart s)).2 h)
  unfold inputBytes
  rw [n]
  simp only [Discv5.Copy.X86_64.readBytes,payload]
  split
  · rename_i guard
    exact (mismatch ⟨guard.1, guard.2.1, guard.2.2.1, guard.2.2.2.1⟩).elim
  · rfl

set_option maxHeartbeats 2000000 in
theorem check_prefix {s u : Cpu} (entry : Entry s) (start : Cursor s.rip 12 u) :
    ∃ t, Retires s.rip u (prefixTrace s.rip u) t ∧
      Cursor s.rip (if prefixMatches u then 16 else 89) t ∧
      t.regs = u.regs.set .rbx (prefixAddress u) ∧ t.mem = u.mem := by
  let a := update u .rbx (u.mem.readN (u.regs.rdi+8#64) 8) (sitePC s.rip 13)
  have pc12 : u.rip + 4#64 = sitePC s.rip 13 := rip_advance start rfl
  have addrEq : Ea.addr {base := some .rdi, disp := 8} u (sitePC s.rip 13) = u.regs.rdi + 8#64 := by
    simp [Ea.addr,Ea.offset,Regs.get]
  have one := moveLoad start .q .rbx {base := some .rdi, disp := 8} 4 _ rfl rfl pc12 addrEq rfl
  change Retires s.rip u [reading s.rip 36 4 (u.regs.rdi+8#64) 8] a ∧ Cursor s.rip 13 a at one
  obtain ⟨ra,ca⟩ := one
  let b := updateFlags a .rbx (prefixAddress u) (Flags.add .q a.regs.rbx a.regs.rdi a.flags) (sitePC s.rip 14)
  have pc13 : a.rip + 3#64 = sitePC s.rip 14 := rip_advance ca rfl
  have two := addReg ca .q .rbx .rdi 3 rfl pc13 rfl
  simp only [full_view,get_full,Flags.addResult,trunc_full,Regs.get] at two
  have addrSum : a.regs.rbx + a.regs.rdi = prefixAddress u := by
    unfold prefixAddress
    change u.mem.readN (u.regs.rdi+8#64) 8 + u.regs.rdi = _
    rw [BitVec.add_comm]
  rw [addrSum] at two
  have rbcb : Retires s.rip a [plain s.rip 40 3] b ∧ Cursor s.rip 14 b := two
  obtain ⟨rb,cb⟩ := rbcb
  let c := {(advance b (sitePC s.rip 15)) with
    flags := Flags.sub .d (u.mem.readN (prefixAddress u) 4) 980577893#64 b.flags}
  have pc14 : b.rip + 6#64 = sitePC s.rip 15 := rip_advance cb rfl
  have memAddr : Ea.addr {base := some .rbx} b (sitePC s.rip 15) = prefixAddress u := by
    simp [Ea.addr,Ea.offset,b,updateFlags,update,Regs.get,Regs.set]
  have three := compareMemImm cb .d {base := some .rbx} 6 _ 980577893#64 rfl rfl pc14 memAddr
  change Retires s.rip b [reading s.rip 43 6 (prefixAddress u) 4] c ∧ Cursor s.rip 15 c at three
  obtain ⟨rc,cc⟩ := three
  have pc15 : c.rip + 6#64 = sitePC s.rip 16 := rip_advance cc rfl
  have target : c.rip + 6#64 + 259#64 = sitePC s.rip 89 := by
    rw [cc.rip]
    change s.rip + 49#64 + 6#64 + 259#64 = s.rip + 314#64
    rw [BitVec.add_assoc,BitVec.add_assoc]
    rfl
  have ccValue : Cc.eval .ne c.flags = !(prefixMatches u) := compare_prefix _ _
  obtain ⟨rd,cd⟩ := branch cc .ne 259 6 rfl target pc15 (siteCanonical entry 89) _ ccValue
  refine ⟨_,ra.trans (rb.trans (rc.trans rd)),?_,?_,rfl⟩
  · cases test : prefixMatches u <;> simpa [test] using cd
  · change (u.regs.set .rbx (u.mem.readN (u.regs.rdi+8#64) 8)).set .rbx (prefixAddress u)
      = u.regs.set .rbx (prefixAddress u)
    rfl

end Discv5.ENRTextDecode.X86_64
