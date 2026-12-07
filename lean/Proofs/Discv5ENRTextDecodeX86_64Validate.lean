import Proofs.Discv5ENRTextDecodeX86_64Class

namespace Discv5.ENRTextDecode.X86_64

open X86 Discv5.Baseline

def loadedAddress (u : Cpu) : Address := u.regs.rbx + u.regs.rcx

def validationCheck (base : Address) : List Access := [plain base 82 3, plain base 85 2]

private theorem loop_check {s u : Cpu} (entry : Entry s) (start : Cursor s.rip 23 u) :
    ∃ t, Retires s.rip u (validationCheck s.rip) t ∧
      Cursor s.rip (if u.regs.r12.toNat ≤ u.regs.rcx.toNat then 41 else 25) t ∧
      t.regs = u.regs ∧ t.mem = u.mem := by
  have pc23 : u.rip + 3#64 = sitePC s.rip 24 := rip_advance start rfl
  obtain ⟨ra,ca⟩ := compareReg start .q .rcx .r12 3 rfl pc23
  have pc24 := rip_advance ca (next:=25) rfl
  have cc : Cc.eval .ae (Flags.sub .q (u.getReg .q .rcx) (u.getReg .q .r12) u.flags) =
      decide (u.regs.r12.toNat ≤ u.regs.rcx.toNat) := by
    simp [cc_ae_of_sub,Value.uval,get_full,Regs.get]
  obtain ⟨rb,cb⟩ := branch ca .ae 52 2 rfl (relative_target ca 2 52 (next:=41) rfl) pc24
    (siteCanonical entry 41) _ cc
  refine ⟨_,ra.trans rb,?_,rfl,rfl⟩
  by_cases done : u.regs.r12.toNat ≤ u.regs.rcx.toNat
  · simpa only [done,if_pos,decide_true] using cb
  · simpa only [done,if_neg,decide_false] using cb

theorem validation_done {s u : Cpu} (entry : Entry s) (start : Cursor s.rip 23 u)
    (done : u.regs.r12.toNat ≤ u.regs.rcx.toNat) :
    ∃ t, Retires s.rip u (validationCheck s.rip) t ∧ Cursor s.rip 41 t ∧ t.regs = u.regs ∧ t.mem = u.mem := by
  obtain ⟨t,run,next,regs,mem⟩ := loop_check entry start
  exact ⟨t,run,by simpa only [if_pos done] using next,regs,mem⟩

def validationRound (base addr : Address) (char : BitVec 8) : List Access :=
  validationCheck base ++ [reading base 87 4 addr 1, plain base 91 3] ++ classTrace base char

set_option maxHeartbeats 2000000 in
theorem validation_step {s u : Cpu} (entry : Entry s) (start : Cursor s.rip 23 u)
    (more : u.regs.rcx.toNat < u.regs.r12.toNat) :
    ∃ t, Retires s.rip u (validationRound s.rip (loadedAddress u) (u.mem.read (loadedAddress u))) t ∧
      Cursor s.rip (if (alphabet (u.mem.read (loadedAddress u))).isSome then 23 else 89) t ∧
      t.mem = u.mem ∧ t.regs = (((u.regs.set .rcx (u.regs.rcx + 1#64)).set .rdx
        ((u.mem.read (loadedAddress u)).zeroExtend 64)).set .r8 t.regs.r8) := by
  obtain ⟨v,rv,cv,vregs,vmem⟩ := loop_check entry start
  rw [if_neg (by omega : ¬u.regs.r12.toNat ≤ u.regs.rcx.toNat)] at cv
  let byte := u.mem.read (loadedAddress u)
  let a := update v .rdx (byte.zeroExtend 64) (sitePC s.rip 26)
  have pc25 : v.rip + 4#64 = sitePC s.rip 26 := rip_advance cv rfl
  have ea : Ea.addr {base := some .rbx,index := some .rcx,scale := .s1} v (sitePC s.rip 26) = loadedAddress u := by
    simp [Ea.addr,Ea.offset,Regs.get,Scale.toVal,vregs,loadedAddress]
  have ra' := loadByte cv .rdx {base := some .rbx,index := some .rcx,scale := .s1} 4 _ rfl rfl pc25 ea rfl
  have low := loadByteValue v .rdx (loadedAddress u)
  rw [vmem] at low
  dsimp only at ra'
  rw [low] at ra'
  obtain ⟨ra,ca⟩ := ra'
  let b := updateFlags a .rcx (a.regs.rcx+1#64) (Flags.inc .q a.regs.rcx a.flags) (sitePC s.rip 27)
  have pc26 : a.rip + 3#64 = sitePC s.rip 27 := rip_advance ca rfl
  obtain ⟨rb,cb⟩ := increment ca .rcx 3 rfl pc26 rfl
  obtain ⟨t,rt,ct,frame⟩ := validate_class entry cb byte (by rfl)
  refine ⟨t,rv.trans (ra.trans (rb.trans rt)),ct,frame.memory.trans vmem,?_⟩
  rw [frame.registers]
  change (((v.regs.set .rdx (byte.zeroExtend 64)).set .rcx (v.regs.rcx+1#64)).set .r8 t.regs.r8) = _
  rw [vregs]
  rfl

def validationTrace (base : Address) (mem : Mem) (address : Address) : Nat → List Access
  | 0 => validationCheck base
  | n+1 =>
    let byte := mem.read address
    validationRound base address byte ++
      if (alphabet byte).isSome then validationTrace base mem (address+1#64) n else []

structure ValidationFrame (s t : Cpu) : Prop where
  mem : t.mem = s.mem
  rax : t.regs.rax = s.regs.rax
  rbx : t.regs.rbx = s.regs.rbx
  r12 : t.regs.r12 = s.regs.r12
  rbp : t.regs.rbp = s.regs.rbp
  rsp : t.regs.rsp = s.regs.rsp

theorem ValidationFrame.trans {s t u : Cpu} (st : ValidationFrame s t) (tu : ValidationFrame t u) :
    ValidationFrame s u :=
  ⟨tu.mem.trans st.mem,tu.rax.trans st.rax,tu.rbx.trans st.rbx,tu.r12.trans st.r12,
    tu.rbp.trans st.rbp,tu.rsp.trans st.rsp⟩

private theorem alphabet_cons (byte : BitVec 8) (rest : List (BitVec 8)) :
    ((byte::rest).mapM alphabet).isSome = ((alphabet byte).isSome && (rest.mapM alphabet).isSome) := by
  simp only [List.mapM_cons]
  cases alphabet byte <;> cases rest.mapM alphabet <;> rfl

set_option maxHeartbeats 3000000 in
theorem validation_loop {s : Cpu} (entry : Entry s) (n : Nat) {u : Cpu} (start : Cursor s.rip 23 u)
    (remaining : u.regs.rcx.toNat + n = u.regs.r12.toNat) :
    ∃ t, Retires s.rip u (validationTrace s.rip u.mem (loadedAddress u) n) t ∧
      Cursor s.rip (if ((readBytes u.mem (loadedAddress u) n).mapM alphabet).isSome then 41 else 89) t ∧
      ValidationFrame u t := by
  induction n generalizing u with
  | zero =>
    obtain ⟨t,run,next,regs,mem⟩ := validation_done entry start (by omega)
    refine ⟨t,run,next,?_⟩
    refine ⟨mem,?_,?_,?_,?_,?_⟩ <;> rw [regs]
  | succ n ih =>
    have more : u.regs.rcx.toNat < u.regs.r12.toNat := by omega
    obtain ⟨v,rv,cv,mem,regs⟩ := validation_step entry start more
    let byte := u.mem.read (loadedAddress u)
    have frame : ValidationFrame u v := by
      refine ⟨mem,?_,?_,?_,?_,?_⟩ <;> rw [regs] <;> rfl
    have accepted : ((readBytes u.mem (loadedAddress u) (n+1)).mapM alphabet).isSome =
        ((alphabet byte).isSome && ((readBytes u.mem (loadedAddress u+1#64) n).mapM alphabet).isSome) :=
      alphabet_cons byte _
    rw [accepted]
    by_cases valid : (alphabet byte).isSome = true
    · have next : Cursor s.rip 23 v := by simpa only [byte,valid,if_true] using cv
      have counter : v.regs.rcx = u.regs.rcx + 1#64 := by rw [regs]; rfl
      have left : v.regs.rcx.toNat+n = v.regs.r12.toNat := by
        rw [frame.r12,counter,BitVec.toNat_add]
        change ((u.regs.rcx.toNat+1) % 2^64) + n = _
        have length := u.regs.r12.isLt
        rw [Nat.mod_eq_of_lt (by omega)]
        omega
      have pointer : loadedAddress v = loadedAddress u + 1#64 := by
        unfold loadedAddress
        rw [frame.rbx,counter,BitVec.add_assoc]
      obtain ⟨t,rt,ct,ft⟩ := ih next left
      rw [pointer,mem] at rt ct
      refine ⟨t,?_,?_,frame.trans ft⟩
      · simpa only [validationTrace,byte,valid,if_true] using rv.trans rt
      · simpa only [valid,Bool.true_and] using ct
    · have invalid : (alphabet byte).isSome = false := Bool.eq_false_iff.mpr valid
      refine ⟨v,?_,?_,frame⟩
      · simpa only [validationTrace,byte,invalid,Bool.false_eq_true,if_false,List.append_nil] using rv
      · simpa only [byte,invalid,Bool.false_and] using cv

end Discv5.ENRTextDecode.X86_64
