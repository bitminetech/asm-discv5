import Proofs.Discv5LookupStartX86_64Table

namespace Discv5.LookupStart.X86_64
open X86 Discv5.Baseline
open Discv5.NodeAdd.X86_64 (Access continuation)

set_option maxRecDepth 38000
set_option maxHeartbeats 4000000

def loopTarget (n : Address) : Site := if n = 1#64 then 17 else 12

def advanceTrace (base : Address) := [event base 14,event base 15,event base 16]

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
  let t := addRegister s .rbp 1848 (sitePC base 15)
  (decRegister t .r12 (sitePC base 16)).setRip (sitePC base (loopTarget n))

theorem advance_run {initial s : Cpu} {n : Address} (entry : SaveEntry initial)
    (cur : Cursor initial 14 s) (count : s.regs.r12 = n)
    (valid : canonical (sitePC initial.rip 12) = true) :
    Replay initial.rip (continuation initial) s (advanceTrace initial.rip) (advanced initial.rip n s) ∧
      Cursor initial (loopTarget n) (advanced initial.rip n s) := by
  let t := addRegister s .rbp 1848 (sitePC initial.rip 15)
  let u := decRegister t .r12 (sitePC initial.rip 16)
  obtain ⟨a,ct⟩ := cur.addAt (j := 15) entry .rbp 1848 7 rfl rfl
  obtain ⟨b,cu,z⟩ := ct.decAt (j := 16) entry .r12 rfl rfl
  change Cursor initial 16 u at cu
  change u.flags.zf = (s.regs.r12 == 1#64) at z
  have jump : step (instructionAt 16) u = advanced initial.rip n s := by
    have ok (_ : Cc.ne.eval u.flags = true) :
        canonical (u.rip + BitVec.ofNat 64 2 + (-19)) = true := by
      rw [cu.pc,BitVec.add_assoc,site_add _ 16 12 _ rfl]
      exact valid
    change step ⟨.jcc .ne (-19),2⟩ u = u.setRip (sitePC initial.rip (loopTarget n))
    rw [step_jcc .ne (-19) cu.live ok,show Cc.ne.eval u.flags = !u.flags.zf from rfl,z,count,loopTarget]
    by_cases h : n = 1#64
    · rw [h]
      rw [if_neg (by decide),if_pos rfl,cu.pc,site_add _ 16 17 _ rfl] <;> rfl
    · rw [if_pos (by simp [h]),if_neg h,cu.pc,BitVec.add_assoc,site_add _ 16 12 _ rfl] <;> rfl
  have obs : observe u (instructionAt 16) = event initial.rip 16 :=
    congrArg (fun pc => (⟨pc,2,none,none⟩ : Access)) cu.pc
  exact ⟨a.append (b.append (cu.instruction entry jump obs)),rfl,cur.live,cur.image⟩

def memberTarget (n : Address) : Site := if n = 1#64 then 42 else 33

def stepTrace (base : Address) := [event base 39,event base 40,event base 41]

def stepped (base n : Address) (s : Cpu) :=
  let t := addRegister s .r13 448 (sitePC base 40)
  (decRegister t .r14 (sitePC base 41)).setRip (sitePC base (memberTarget n))

theorem step_run {initial s : Cpu} {n : Address} (entry : SaveEntry initial)
    (cur : Cursor initial 39 s) (count : s.regs.r14 = n)
    (valid : canonical (sitePC initial.rip 33) = true) :
    Replay initial.rip (continuation initial) s (stepTrace initial.rip) (stepped initial.rip n s) ∧
      Cursor initial (memberTarget n) (stepped initial.rip n s) := by
  let t := addRegister s .r13 448 (sitePC initial.rip 40)
  let u := decRegister t .r14 (sitePC initial.rip 41)
  obtain ⟨a,ct⟩ := cur.addAt (j := 40) entry .r13 448 7 rfl rfl
  obtain ⟨b,cu,z⟩ := ct.decAt (j := 41) entry .r14 rfl rfl
  change Cursor initial 41 u at cu
  change u.flags.zf = (s.regs.r14 == 1#64) at z
  have jump : step (instructionAt 41) u = stepped initial.rip n s := by
    have ok (_ : Cc.ne.eval u.flags = true) :
        canonical (u.rip + BitVec.ofNat 64 2 + (-33)) = true := by
      rw [cu.pc,BitVec.add_assoc,site_add _ 41 33 _ rfl]
      exact valid
    change step ⟨.jcc .ne (-33),2⟩ u = u.setRip (sitePC initial.rip (memberTarget n))
    rw [step_jcc .ne (-33) cu.live ok,show Cc.ne.eval u.flags = !u.flags.zf from rfl,z,count,memberTarget]
    by_cases h : n = 1#64
    · rw [h]
      rw [if_neg (by decide),if_pos rfl,cu.pc,site_add _ 41 42 _ rfl] <;> rfl
    · rw [if_pos (by simp [h]),if_neg h,cu.pc,BitVec.add_assoc,site_add _ 41 33 _ rfl] <;> rfl
  have obs : observe u (instructionAt 41) = event initial.rip 41 :=
    congrArg (fun pc => (⟨pc,2,none,none⟩ : Access)) cu.pc
  exact ⟨a.append (b.append (cu.instruction entry jump obs)),rfl,cur.live,cur.image⟩

end Discv5.LookupStart.X86_64
