import Proofs.Discv5RequestsResendX86_64Table

namespace Discv5.RequestsResend.X86_64
open X86 Discv5.Baseline
open Discv5.NodeAdd.X86_64 (Access continuation)

set_option maxRecDepth 38000
set_option maxHeartbeats 4000000

def loopTarget (n : Address) : Site := if n = 1#64 then 45 else 12

def advanceTrace (base : Address) := [event base 42,event base 43,event base 44]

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

def advanced (base n : Address) (s : Cpu) :=
  let t := addRegister s .rbp 152 (sitePC base 43)
  (decRegister t .r12 (sitePC base 44)).setRip (sitePC base (loopTarget n))

theorem advance_run {initial s : Cpu} {n : Address} (entry : SaveEntry initial)
    (cur : Cursor initial 42 s) (count : s.regs.r12 = n)
    (valid : canonical (sitePC initial.rip 12) = true) :
    Replay initial.rip (continuation initial) s (advanceTrace initial.rip) (advanced initial.rip n s) ∧
      Cursor initial (loopTarget n) (advanced initial.rip n s) := by
  let t := addRegister s .rbp 152 (sitePC initial.rip 43)
  let u := decRegister t .r12 (sitePC initial.rip 44)
  obtain ⟨a,ct⟩ := cur.addAt (j := 43) entry .rbp 152 7 rfl rfl
  obtain ⟨b,cu,z⟩ := ct.decAt (j := 44) entry .r12 rfl rfl
  change Cursor initial 44 u at cu
  change u.flags.zf = (s.regs.r12 == 1#64) at z
  have jump : step (instructionAt 44) u = advanced initial.rip n s := by
    have ok (_ : Cc.ne.eval u.flags = true) :
        canonical (u.rip + BitVec.ofNat 64 2 + (-127)) = true := by
      rw [cu.pc,BitVec.add_assoc,site_add _ 44 12 _ rfl]
      exact valid
    change step ⟨.jcc .ne (-127),2⟩ u = u.setRip (sitePC initial.rip (loopTarget n))
    rw [step_jcc .ne (-127) cu.live ok,show Cc.ne.eval u.flags = !u.flags.zf from rfl,z,count,loopTarget]
    by_cases h : n = 1#64
    · rw [h]
      rw [if_neg (by decide),if_pos rfl,cu.pc,site_add _ 44 45 _ rfl] <;> rfl
    · rw [if_pos (by simp [h]),if_neg h,cu.pc,BitVec.add_assoc,site_add _ 44 12 _ rfl] <;> rfl
  have obs : observe u (instructionAt 44) = event initial.rip 44 :=
    congrArg (fun pc => (⟨pc,2,none,none⟩ : Access)) cu.pc
  exact ⟨a.append (b.append (cu.instruction entry jump obs)),rfl,cur.live,cur.image⟩

end Discv5.RequestsResend.X86_64
