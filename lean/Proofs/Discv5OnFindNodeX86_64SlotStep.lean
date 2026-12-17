import Proofs.Discv5OnFindNodeX86_64Member

namespace Discv5.OnFindNode.X86_64
open X86 Discv5.Baseline
open Discv5.NodeAdd.X86_64 (Access continuation)

set_option maxRecDepth 38000
set_option maxHeartbeats 4000000

def decRegister (s : Cpu) (r : GPR) (pc : Address) : Cpu :=
  {s with
    regs := s.regs.set r (s.regs.get r - 1)
    flags := Flags.dec .q (s.regs.get r) s.flags
    rip := pc}

theorem Cursor.decAt {initial s : Cpu} {i j : Site} (entry : SaveEntry initial)
    (start : Cursor initial i s) (r : GPR) (op : instructionAt i = ⟨.un .dec .q (.reg r), 3⟩)
    (next : BitVec.ofNat 64 offsets[i.val]! + 3#64 = BitVec.ofNat 64 offsets[j.val]!) :
    let t := decRegister s r (sitePC initial.rip j)
    Replay initial.rip (continuation initial) s [event initial.rip i] t ∧
    Cursor initial j t ∧ t.flags.zf = (s.regs.get r == 1#64) := by
  have effect : step (instructionAt i) s = decRegister s r (sitePC initial.rip j) := by
    rw [op, step_dec_reg .q r start.live, start.pc, site_add _ i j 3#64 next]
    simp [decRegister, Cpu.getReg, Flags.subResult, Value.writeView_q]
  have obs : observe s (instructionAt i) = event initial.rip i := by
    unfold event
    rw [op]
    exact congrArg (fun p => (⟨p, 3, none, none⟩ : Access)) start.pc
  exact ⟨start.instruction entry effect obs, ⟨rfl, start.live, start.image⟩,
    Discv5.IPLAN.X86_64.sub_zf_q _ _ _⟩

def memberTarget (n : Address) : Site := if n = 1#64 then 81 else 64

def stepTrace (base : Address) := [event base 78,event base 79,event base 80]

def stepped (base n : Address) (s : Cpu) :=
  let t := addRegister s .rbx 448 (sitePC base 79)
  (decRegister t .rbp (sitePC base 80)).setRip (sitePC base (memberTarget n))

theorem step_run {initial s : Cpu} {n : Address} (entry : SaveEntry initial)
    (cur : Cursor initial 78 s) (count : s.regs.rbp = n)
    (valid : canonical (sitePC initial.rip 64) = true) :
    Replay initial.rip (continuation initial) s (stepTrace initial.rip) (stepped initial.rip n s) ∧
      Cursor initial (memberTarget n) (stepped initial.rip n s) := by
  let t := addRegister s .rbx 448 (sitePC initial.rip 79)
  let u := decRegister t .rbp (sitePC initial.rip 80)
  obtain ⟨a,ct⟩ := cur.addAt (j := 79) entry .rbx 448 7 rfl rfl
  obtain ⟨b,cu,z⟩ := ct.decAt (j := 80) entry .rbp rfl rfl
  change Cursor initial 80 u at cu
  change u.flags.zf = (s.regs.rbp == 1#64) at z
  have jump : step (instructionAt 80) u = stepped initial.rip n s := by
    have ok (_ : Cc.ne.eval u.flags = true) :
        canonical (u.rip + BitVec.ofNat 64 2 + (-63)) = true := by
      rw [cu.pc,BitVec.add_assoc,site_add _ 80 64 _ rfl]
      exact valid
    change step ⟨.jcc .ne (-63),2⟩ u = u.setRip (sitePC initial.rip (memberTarget n))
    rw [step_jcc .ne (-63) cu.live ok,show Cc.ne.eval u.flags = !u.flags.zf from rfl,z,count,memberTarget]
    by_cases h : n = 1#64
    · rw [h]
      rw [if_neg (by decide),if_pos rfl,cu.pc,site_add _ 80 81 _ rfl] <;> rfl
    · rw [if_pos (by simp [h]),if_neg h,cu.pc,BitVec.add_assoc,site_add _ 80 64 _ rfl] <;> rfl
  have obs : observe u (instructionAt 80) = event initial.rip 80 :=
    congrArg (fun pc => (⟨pc,2,none,none⟩ : Access)) cu.pc
  exact ⟨a.append (b.append (cu.instruction entry jump obs)),rfl,cur.live,cur.image⟩

end Discv5.OnFindNode.X86_64
