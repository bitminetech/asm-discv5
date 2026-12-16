import Proofs.Discv5NodesRecordX86_64Saved
import Proofs.Discv5ChallengeFindX86_64Expiry
import X86.Theorems

namespace Discv5.NodesRecord.X86_64
open X86 Discv5.Baseline
open Discv5.NodeAdd.X86_64 (Access continuation)

set_option maxRecDepth 6000
set_option maxHeartbeats 1500000

def movePC (s : Cpu) (dst : GPR) (value pc : Address) : Cpu :=
  {s with regs := s.regs.set dst value, rip := pc}

def event (base : Address) (i : Site) : Access :=
  ⟨sitePC base i, (instructionAt i).len, none, none⟩

theorem Cursor.moveAt {initial s : Cpu} {i j : Site} (entry : SaveEntry initial)
    (start : Cursor initial i s) (dst src : GPR) (len : Nat)
    (op : instructionAt i = ⟨.mov .q (.reg dst) (.reg src), len⟩)
    (next : BitVec.ofNat 64 offsets[i.val]! + BitVec.ofNat 64 len = BitVec.ofNat 64 offsets[j.val]!) :
    let t := movePC s dst (s.regs.get src) (sitePC initial.rip j)
    Replay initial.rip (continuation initial) s [event initial.rip i] t ∧ Cursor initial j t := by
  let t := movePC s dst (s.regs.get src) (sitePC initial.rip j)
  have effect : step (instructionAt i) s = t := by
    rw [op, step_mov_reg_reg .q dst src start.live, start.pc, site_add _ i j _ next]
    simp [t, movePC, Value.writeView_q, Cpu.getReg]
  have observation : observe s (instructionAt i) = event initial.rip i := by
    unfold event
    rw [op]
    exact congrArg (fun p => (⟨p, len, none, none⟩ : Access)) start.pc
  exact ⟨start.instruction entry effect observation,rfl,start.live,start.image⟩

theorem Cursor.loadAt {initial s : Cpu} {i j : Site} (entry : SaveEntry initial)
    (start : Cursor initial i s) (dst : GPR) (ea : Ea) (len : Nat)
    (op : instructionAt i = ⟨.mov .q (.reg dst) (.mem ea), len⟩) (unlocked : ea.lock = false)
    (next : BitVec.ofNat 64 offsets[i.val]! + BitVec.ofNat 64 len = BitVec.ofNat 64 offsets[j.val]!) :
    let address := ea.addr s (s.rip + BitVec.ofNat 64 len)
    let t := movePC s dst (s.mem.readSize .q address) (sitePC initial.rip j)
    Replay initial.rip (continuation initial) s [⟨sitePC initial.rip i, len, some (address, 8), none⟩] t ∧ Cursor initial j t := by
  have effect : step (instructionAt i) s = movePC s dst (s.mem.readSize .q (ea.addr s (s.rip + BitVec.ofNat 64 len))) (sitePC initial.rip j) := by
    rw [op, step_mov_reg_mem .q dst ea start.live unlocked, start.pc, site_add _ i j _ next]
    simp [movePC, Value.writeView_q]
  have obs : observe s (instructionAt i) = ⟨sitePC initial.rip i, len, some (ea.addr s (s.rip + BitVec.ofNat 64 len), 8), none⟩ := by
    rw [op]
    change (⟨s.rip, len, some (ea.addr s (s.rip + BitVec.ofNat 64 len), 8), none⟩ : Access) = _
    rw [start.pc]
  exact ⟨start.instruction entry effect obs, ⟨rfl, start.live, start.image⟩⟩


def guardTarget (kind : Address) : Site := if kind ≠ 2#64 then 96 else 13

def guardTrace (initial : Cpu) (item : Address) : List Access :=
  [event initial.rip 7,event initial.rip 8,event initial.rip 9,event initial.rip 10,
    ⟨sitePC initial.rip 11,4,some (item,8),none⟩,event initial.rip 12]

def guarded (initial s : Cpu) (kind : Address) : Cpu :=
  {s with
    regs := {s.regs with r15 := s.regs.rdi, rbx := s.regs.rsi, rbp := s.regs.rdx, r12 := s.regs.rcx},
    flags := Flags.sub .q kind 2 s.flags, rip := sitePC initial.rip (guardTarget kind)}

theorem sub_zf (a b : Address) (flags : Flags) : (Flags.sub .q a b flags).zf = (a == b) := by
  change (Value.trunc .q (Value.trunc .q (a - b)) == 0#64) = (a == b)
  simp only [Value.trunc_q]
  apply Bool.eq_iff_iff.mpr
  simp only [beq_iff_eq]
  constructor
  · intro h
    exact (by simpa [h] using (BitVec.sub_add_cancel a b).symm)
  · intro h
    rw [h,BitVec.sub_self]

theorem guard_run {initial s : Cpu} (entry : SaveEntry initial)
    (cursor : Cursor initial 7 s) {item kind : Address}
    (arg : s.regs.rsi = item) (tag : s.mem.readSize .q item = kind)
    (canonicalExit : canonical (sitePC initial.rip 96) = true) :
    Replay initial.rip (continuation initial) s (guardTrace initial item) (guarded initial s kind) ∧
    Cursor initial (guardTarget kind) (guarded initial s kind) := by
  let a := movePC s .r15 s.regs.rdi (sitePC initial.rip 8)
  let b := movePC a .rbx s.regs.rsi (sitePC initial.rip 9)
  let c := movePC b .rbp s.regs.rdx (sitePC initial.rip 10)
  let d := movePC c .r12 s.regs.rcx (sitePC initial.rip 11)
  let e := {d with flags := Flags.sub .q kind 2 s.flags, rip := sitePC initial.rip 12}
  let ea : Ea := {base := some .rbx, disp := 0}
  obtain ⟨r7,ca⟩ := cursor.moveAt (j := 8) entry .r15 .rdi 3 rfl (by decide)
  obtain ⟨r8,cb⟩ := ca.moveAt (j := 9) entry .rbx .rsi 3 rfl (by decide)
  obtain ⟨r9,cc⟩ := cb.moveAt (j := 10) entry .rbp .rdx 3 rfl (by decide)
  obtain ⟨r10,cd⟩ := cc.moveAt (j := 11) entry .r12 .rcx 3 rfl (by decide)
  change Cursor initial 11 d at cd
  have addr : ea.addr d (d.rip + BitVec.ofNat 64 4) = item := by
    simp [ea,Ea.addr,Ea.offset,d,c,b,a,movePC,Regs.get,Regs.set,arg]
  have cmp : step (instructionAt 11) d = e := by
    change step ⟨.bin .cmp .q (.mem ea) (.imm 2),4⟩ d = _
    rw [step_cmp_mem_imm .q ea 2 cd.live rfl,addr,show d.mem.readSize .q item = kind from tag,
      cd.pc,site_add _ 11 12 _ (by decide)]
    rfl
  have obs : observe d (instructionAt 11) = ⟨sitePC initial.rip 11,4,some (item,8),none⟩ := by
    change (⟨d.rip,4,some (ea.addr d (d.rip + BitVec.ofNat 64 4),8),none⟩ : Access) = _
    rw [addr,cd.pc]
  have r11 := cd.instruction entry cmp obs
  have ce : Cursor initial 12 e := ⟨rfl,cursor.live,cursor.image⟩
  have test : Cc.ne.eval e.flags = decide (kind ≠ 2#64) := by
    change (!(Flags.sub .q kind 2#64 s.flags).zf) = _
    rw [sub_zf]
    apply Bool.eq_iff_iff.mpr
    simp
  have branch : step (instructionAt 12) e = guarded initial s kind := by
    have ok (_ : Cc.ne.eval e.flags = true) : canonical (e.rip + BitVec.ofNat 64 6 + 393) = true := by
      rw [ce.pc, BitVec.add_assoc, site_add _ 12 96 _ (by decide)]
      exact canonicalExit
    change step ⟨.jcc .ne 393,6⟩ e = e.setRip (sitePC initial.rip (guardTarget kind))
    rw [step_jcc .ne 393 ce.live ok,test]
    by_cases h : kind ≠ 2#64
    · rw [if_pos (decide_eq_true h),guardTarget,if_pos h,ce.pc,BitVec.add_assoc,site_add _ 12 96 _ (by decide)]
      rfl
    · rw [if_neg (by simp [h]),guardTarget,if_neg h,ce.pc,site_add _ 12 13 _ (by decide)]
      rfl
  have r12 := ce.instruction entry branch (show observe e (instructionAt 12) = event initial.rip 12 from rfl)
  exact ⟨r7.append (r8.append (r9.append (r10.append (r11.append r12)))),rfl,cursor.live,cursor.image⟩

end Discv5.NodesRecord.X86_64
