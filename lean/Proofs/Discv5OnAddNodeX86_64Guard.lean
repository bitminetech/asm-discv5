import Proofs.Discv5OnAddNodeX86_64Saved
import Proofs.Discv5ChallengeFindX86_64Expiry
import X86.Theorems

namespace Discv5.OnAddNode.X86_64
open X86 Discv5.Baseline
open Discv5.NodeAdd.X86_64 (Access continuation observe)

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


def guardTarget (len : Address) : Site := if 300 < len.toNat then 31 else 12

def guardTrace (initial : Cpu) (src : Address) : List Access :=
  [event initial.rip 7,event initial.rip 8,⟨sitePC initial.rip 9,4,some (src+16#64,8),none⟩,
    event initial.rip 10,event initial.rip 11]

def guarded (initial s : Cpu) (len : Address) : Cpu :=
  {s with
    regs := {s.regs with r15 := s.regs.rdi, rbx := s.regs.rsi, rbp := len},
    flags := Flags.sub .q len 300 s.flags, rip := sitePC initial.rip (guardTarget len)}

theorem guard_run {initial s : Cpu} (entry : SaveEntry initial)
    (cursor : Cursor initial 7 s) {src len : Address}
    (ev : s.regs.rsi = src) (count : s.mem.readSize .q (src+16#64) = len)
    (canonicalExit : canonical (sitePC initial.rip 31) = true) :
    Replay initial.rip (continuation initial) s (guardTrace initial src) (guarded initial s len) ∧
    Cursor initial (guardTarget len) (guarded initial s len) := by
  let a := movePC s .r15 s.regs.rdi (sitePC initial.rip 8)
  let b := movePC a .rbx s.regs.rsi (sitePC initial.rip 9)
  let c := movePC b .rbp len (sitePC initial.rip 10)
  let d := {c with flags := Flags.sub .q len 300 s.flags, rip := sitePC initial.rip 11}
  let ea : Ea := {base := some .rbx, disp := 16}
  obtain ⟨r7,ca⟩ := cursor.moveAt (j := 8) entry .r15 .rdi 3 rfl (by decide)
  obtain ⟨r8,cb⟩ := ca.moveAt (j := 9) entry .rbx .rsi 3 rfl (by decide)
  change Cursor initial 9 b at cb
  have addr : ea.addr b (b.rip + BitVec.ofNat 64 4) = src + 16#64 := by
    simp [ea, Ea.addr, Ea.offset, b, movePC, Regs.get, Regs.set, ev]
  have load := cb.loadAt (j := 10) entry .rbp ea 4 rfl rfl (by decide)
  dsimp only at load
  rw [addr, show b.mem.readSize .q (src+16#64) = len from count] at load
  obtain ⟨r9,cc⟩ := load
  change Cursor initial 10 c at cc
  have cmp : step (instructionAt 10) c = d := by
    change step ⟨.bin .cmp .q (.reg .rbp) (.imm 300),7⟩ c =
      {c with rip := sitePC initial.rip 11, flags := Flags.sub .q (c.regs.get .rbp) 300 c.flags}
    rw [step_cmp_reg_imm .q .rbp 300 cc.live, cc.pc, site_add _ 10 11 _ (by decide)]
    have mask (x : Address) : x &&& 18446744073709551615#64 = x := BitVec.and_allOnes
    simp [Cpu.getReg, Value.trunc, Size.mask, mask]
  have r10 := cc.instruction entry cmp (show observe c (instructionAt 10) = event initial.rip 10 from rfl)
  have cd : Cursor initial 11 d := ⟨rfl,cursor.live,cursor.image⟩
  have high : Cc.a.eval d.flags = decide (300 < len.toNat) :=
    ChallengeFind.X86_64.above len 300 s.flags
  have branch : step (instructionAt 11) d = guarded initial s len := by
    have ok (_ : Cc.a.eval d.flags = true) : canonical (d.rip + BitVec.ofNat 64 2 + 98) = true := by
      rw [cd.pc, BitVec.add_assoc, site_add _ 11 31 _ (by decide)]
      exact canonicalExit
    change step ⟨.jcc .a 98,2⟩ d = d.setRip (sitePC initial.rip (guardTarget len))
    rw [step_jcc .a 98 cd.live ok, high]
    by_cases h : 300 < len.toNat
    · rw [if_pos (decide_eq_true h), guardTarget, if_pos h, cd.pc, BitVec.add_assoc, site_add _ 11 31 _ (by decide)]
      rfl
    · rw [if_neg (by simp [h]), guardTarget, if_neg h, cd.pc, site_add _ 11 12 _ (by decide)]
      rfl
  have r11 := cd.instruction entry branch (show observe d (instructionAt 11) = event initial.rip 11 from rfl)
  exact ⟨r7.append (r8.append (r9.append (r10.append r11))), rfl,cursor.live,cursor.image⟩

end Discv5.OnAddNode.X86_64
