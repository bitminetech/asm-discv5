import Proofs.Discv5TimersX86_64Checks
namespace Discv5.Timers.X86_64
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

def requestLoopTarget (n : Address) : Site := if n = 1#64 then 25 else 12

def requestLoopTrace (base : Address) := [event base 22,event base 23,event base 24]

def requestLoopState (base n : Address) (s : Cpu) :=
  let t := addRegister s .rbp 152 (sitePC base 23)
  (decRegister t .r12 (sitePC base 24)).setRip (sitePC base (requestLoopTarget n))

theorem requestLoop_run {initial s : Cpu} {n : Address} (entry : SaveEntry initial)
    (cur : Cursor initial 22 s) (count : s.regs.r12 = n)
    (valid : canonical (sitePC initial.rip 12) = true) :
    Replay initial.rip (continuation initial) s (requestLoopTrace initial.rip) (requestLoopState initial.rip n s) ∧
      Cursor initial (requestLoopTarget n) (requestLoopState initial.rip n s) := by
  let t := addRegister s .rbp 152 (sitePC initial.rip 23)
  let u := decRegister t .r12 (sitePC initial.rip 24)
  obtain ⟨a,ct⟩ := cur.addAt (j := 23) entry .rbp 152 7 rfl rfl
  obtain ⟨b,cu,z⟩ := ct.decAt (j := 24) entry .r12 rfl rfl
  change Cursor initial 24 u at cu
  change u.flags.zf = (s.regs.r12 == 1#64) at z
  have jump : step (instructionAt 24) u = requestLoopState initial.rip n s := by
    have ok (_ : Cc.ne.eval u.flags = true) :
        canonical (u.rip + BitVec.ofNat 64 2 + (-50#64)) = true := by
      rw [cu.pc,BitVec.add_assoc,site_add _ 24 12 _ rfl]
      exact valid
    change step ⟨.jcc .ne (-50#64),2⟩ u = u.setRip (sitePC initial.rip (requestLoopTarget n))
    rw [step_jcc .ne (-50#64) cu.live ok,show Cc.ne.eval u.flags = !u.flags.zf from rfl,z,count,requestLoopTarget]
    by_cases h : n = 1#64
    · rw [h]
      rw [if_neg (by decide),if_pos rfl,cu.pc,site_add _ 24 25 _ rfl] <;> rfl
    · rw [if_pos (by simp [h]),if_neg h,cu.pc,BitVec.add_assoc,site_add _ 24 12 _ rfl] <;> rfl
  have obs : observe u (instructionAt 24) = event initial.rip 24 :=
    congrArg (fun pc => (⟨pc,2,none,none⟩ : Access)) cu.pc
  exact ⟨a.append (b.append (cu.instruction entry jump obs)),rfl,cur.live,cur.image⟩

def peerLoopTarget (n : Address) : Site := if n = 1#64 then 47 else 32

def peerLoopTrace (base : Address) := [event base 44,event base 45,event base 46]

def peerLoopState (base n : Address) (s : Cpu) :=
  let t := addRegister s .rbp 448 (sitePC base 45)
  (decRegister t .r12 (sitePC base 46)).setRip (sitePC base (peerLoopTarget n))

theorem peerLoop_run {initial s : Cpu} {n : Address} (entry : SaveEntry initial)
    (cur : Cursor initial 44 s) (count : s.regs.r12 = n)
    (valid : canonical (sitePC initial.rip 32) = true) :
    Replay initial.rip (continuation initial) s (peerLoopTrace initial.rip) (peerLoopState initial.rip n s) ∧
      Cursor initial (peerLoopTarget n) (peerLoopState initial.rip n s) := by
  let t := addRegister s .rbp 448 (sitePC initial.rip 45)
  let u := decRegister t .r12 (sitePC initial.rip 46)
  obtain ⟨a,ct⟩ := cur.addAt (j := 45) entry .rbp 448 7 rfl rfl
  obtain ⟨b,cu,z⟩ := ct.decAt (j := 46) entry .r12 rfl rfl
  change Cursor initial 46 u at cu
  change u.flags.zf = (s.regs.r12 == 1#64) at z
  have jump : step (instructionAt 46) u = peerLoopState initial.rip n s := by
    have ok (_ : Cc.ne.eval u.flags = true) :
        canonical (u.rip + BitVec.ofNat 64 2 + (-53#64)) = true := by
      rw [cu.pc,BitVec.add_assoc,site_add _ 46 32 _ rfl]
      exact valid
    change step ⟨.jcc .ne (-53#64),2⟩ u = u.setRip (sitePC initial.rip (peerLoopTarget n))
    rw [step_jcc .ne (-53#64) cu.live ok,show Cc.ne.eval u.flags = !u.flags.zf from rfl,z,count,peerLoopTarget]
    by_cases h : n = 1#64
    · rw [h]
      rw [if_neg (by decide),if_pos rfl,cu.pc,site_add _ 46 47 _ rfl] <;> rfl
    · rw [if_pos (by simp [h]),if_neg h,cu.pc,BitVec.add_assoc,site_add _ 46 32 _ rfl] <;> rfl
  have obs : observe u (instructionAt 46) = event initial.rip 46 :=
    congrArg (fun pc => (⟨pc,2,none,none⟩ : Access)) cu.pc
  exact ⟨a.append (b.append (cu.instruction entry jump obs)),rfl,cur.live,cur.image⟩

def lookupLoopTarget (n : Address) : Site := if n = 1#64 then 79 else 73

def lookupLoopTrace (base : Address) := [event base 76,event base 77,event base 78]

def lookupLoopState (base n : Address) (s : Cpu) :=
  let t := addRegister s .rbp 1848 (sitePC base 77)
  (decRegister t .r12 (sitePC base 78)).setRip (sitePC base (lookupLoopTarget n))

theorem lookupLoop_run {initial s : Cpu} {n : Address} (entry : SaveEntry initial)
    (cur : Cursor initial 76 s) (count : s.regs.r12 = n)
    (valid : canonical (sitePC initial.rip 73) = true) :
    Replay initial.rip (continuation initial) s (lookupLoopTrace initial.rip) (lookupLoopState initial.rip n s) ∧
      Cursor initial (lookupLoopTarget n) (lookupLoopState initial.rip n s) := by
  let t := addRegister s .rbp 1848 (sitePC initial.rip 77)
  let u := decRegister t .r12 (sitePC initial.rip 78)
  obtain ⟨a,ct⟩ := cur.addAt (j := 77) entry .rbp 1848 7 rfl rfl
  obtain ⟨b,cu,z⟩ := ct.decAt (j := 78) entry .r12 rfl rfl
  change Cursor initial 78 u at cu
  change u.flags.zf = (s.regs.r12 == 1#64) at z
  have jump : step (instructionAt 78) u = lookupLoopState initial.rip n s := by
    have ok (_ : Cc.ne.eval u.flags = true) :
        canonical (u.rip + BitVec.ofNat 64 2 + (-23#64)) = true := by
      rw [cu.pc,BitVec.add_assoc,site_add _ 78 73 _ rfl]
      exact valid
    change step ⟨.jcc .ne (-23#64),2⟩ u = u.setRip (sitePC initial.rip (lookupLoopTarget n))
    rw [step_jcc .ne (-23#64) cu.live ok,show Cc.ne.eval u.flags = !u.flags.zf from rfl,z,count,lookupLoopTarget]
    by_cases h : n = 1#64
    · rw [h]
      rw [if_neg (by decide),if_pos rfl,cu.pc,site_add _ 78 79 _ rfl] <;> rfl
    · rw [if_pos (by simp [h]),if_neg h,cu.pc,BitVec.add_assoc,site_add _ 78 73 _ rfl] <;> rfl
  have obs : observe u (instructionAt 78) = event initial.rip 78 :=
    congrArg (fun pc => (⟨pc,2,none,none⟩ : Access)) cu.pc
  exact ⟨a.append (b.append (cu.instruction entry jump obs)),rfl,cur.live,cur.image⟩

end Discv5.Timers.X86_64
