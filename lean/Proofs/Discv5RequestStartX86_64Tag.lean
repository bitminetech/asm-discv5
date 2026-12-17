import Proofs.Discv5RequestStartX86_64Deadline

namespace Discv5.RequestStart.X86_64
open X86 Discv5.Baseline
open Discv5.NodeAdd.X86_64 (Access continuation)

set_option maxRecDepth 38000
set_option maxHeartbeats 4000000

open Discv5.ChallengeFind.X86_64 (increment)

theorem Cursor.incAt {initial s : Cpu} {i j : Site} (entry : SaveEntry initial)
    (start : Cursor initial i s) (r : GPR) (len : Nat) (op : instructionAt i = ⟨.un .inc .q (.reg r), len⟩)
    (next : BitVec.ofNat 64 offsets[i.val]! + BitVec.ofNat 64 len = BitVec.ofNat 64 offsets[j.val]!) :
    let t := increment s r (sitePC initial.rip j)
    Replay initial.rip (continuation initial) s [event initial.rip i] t ∧ Cursor initial j t := by
  refine ⟨start.instruction entry ?_ ?_,rfl,start.live,start.image⟩
  · rw [op, step_inc_reg .q r start.live, start.pc, site_add _ i j _ next]
    simp [increment, Cpu.getReg, Flags.addResult, Value.writeView_q]
  · unfold event
    rw [op]
    exact congrArg (fun p => (⟨p, len, none, none⟩ : Access)) start.pc

def idTrace (base work root slot : Address) : List Access :=
  [readEvent base 29 (work+8) 8,readEvent base 30 (root+176) 8,event base 31,
    writeEvent base 32 (root+176),writeEvent base 33 (slot+104)]

def tagged (base root slot prev : Address) (s : Cpu) :=
  let t := movePC s .rcx root (sitePC base 30)
  let u := movePC t .rax prev (sitePC base 31)
  let v := increment u .rax (sitePC base 32)
  let w := putWord v (sitePC base 33) (root+176) (prev+1)
  putWord w (sitePC base 34) (slot+104) (prev+1)

theorem id_run {initial s : Cpu} {work root slot prev : Address}
    (entry : SaveEntry initial) (cur : Cursor initial 29 s)
    (arg : s.regs.r15 = work) (dst : s.regs.r14 = slot)
    (state : s.mem.readSize .q (work+8) = root) (counter : s.mem.readSize .q (root+176) = prev)
    (sep : ∀ z < 8, ¬(callerCode initial).Contains (root+176 + BitVec.ofNat 64 z))
    (away : ∀ z < 8, ¬(callerCode initial).Contains (slot+104 + BitVec.ofNat 64 z)) :
    Replay initial.rip (continuation initial) s (idTrace initial.rip work root slot)
        (tagged initial.rip root slot prev s) ∧ Cursor initial 34 (tagged initial.rip root slot prev s) := by
  have a := cur.loadAt (j := 30) entry .rcx .r15 8 4 rfl rfl
  dsimp only at a
  rw [show s.regs.get .r15 = work from arg,state] at a
  let t := movePC s .rcx root (sitePC initial.rip 30)
  have b := a.2.loadAt (j := 31) entry .rax .rcx 176 7 rfl rfl
  dsimp only at b
  have word : t.mem.readSize .q (t.regs.get .rcx+176) = prev := counter
  unfold t at word
  rw [word] at b
  obtain ⟨d,cv⟩ := b.2.incAt (j := 32) entry .rax 3 rfl rfl
  obtain ⟨e,cw⟩ := cv.store (j := 33) entry .rcx 176 (root+176) (prev+1) 7
    rfl (.inr ⟨.rax,rfl,rfl⟩) rfl sep
  obtain ⟨f,cz⟩ := cw.store (j := 34) entry .r14 104 (slot+104) (prev+1) 4
    (congrArg (· + 104) dst) (.inr ⟨.rax,rfl,rfl⟩) rfl away
  exact ⟨a.1.append (b.1.append (d.append (e.append f))),cz⟩

end Discv5.RequestStart.X86_64
