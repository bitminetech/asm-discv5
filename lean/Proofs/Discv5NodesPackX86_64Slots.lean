import Proofs.Discv5NodesPackX86_64Local

namespace Discv5.NodesPack.X86_64
open X86 Discv5.Baseline
open Discv5.NodeAdd.X86_64 (Access continuation)

set_option maxRecDepth 38000
set_option maxHeartbeats 4000000


open Discv5.ChallengeFind.X86_64 (writeWord)

variable {initial s : Cpu}

def beginGroup (base : Address) (s : Cpu) :=
  let t := writeWord s (s.regs.rsp+0) s.regs.r13 (sitePC base 14)
  writeWord t (t.regs.rsp+8) 0 (sitePC base 15)

def beginGroupTrace (base sp : Address) := [writeEvent base 13 (sp+0),writeEvent base 14 (sp+8)]

theorem beginGroup_run (entry : SaveEntry initial) (cur : Cursor initial 13 s)
    (sp : s.regs.rsp = (stack initial).base) :
    Replay initial.rip (continuation initial) s (beginGroupTrace initial.rip s.regs.rsp) (beginGroup initial.rip s) ∧
      Cursor initial 15 (beginGroup initial.rip s) := by
  obtain ⟨a,ct⟩ := cur.storeAt (j := 14) entry .rsp .r13 0 4 rfl rfl (by
    change ImageLoaded _ (s.mem.writeSize .q (s.regs.rsp+0) _)
    rw [sp]
    exact local_image entry cur.image _ 0 (by decide))
  obtain ⟨b,cu⟩ := ct.clearAt (j := 15) entry .rsp 8 9 rfl rfl (by
    let t := writeWord s (s.regs.rsp+0) s.regs.r13 (sitePC initial.rip 14)
    change ImageLoaded _ (t.mem.writeSize .q (s.regs.rsp+8) 0)
    have h := local_image entry ct.image 0 8 (by decide)
    rw [← sp] at h
    exact h)
  exact ⟨a.append b,cu⟩

def sendSetup (base : Address) (s : Cpu) :=
  let t := movePC s .rdi s.regs.r15 (sitePC base 30)
  let u := movePC t .rsi (s.mem.readSize .q (s.regs.rsp+0)) (sitePC base 31)
  let v := movePC u .rdx s.regs.r13 (sitePC base 32)
  let w := movePC v .rcx s.regs.r12 (sitePC base 33)
  movePC w .r8 (s.mem.readSize .q (s.regs.rsp+8)) (sitePC base 34)

def sendSetupTrace (base sp : Address) :=
  [event base 29,readEvent base 30 (sp+0) 8,event base 31,event base 32,readEvent base 33 (sp+8) 8]

theorem sendSetup_run (entry : SaveEntry initial) (cur : Cursor initial 29 s) :
    Replay initial.rip (continuation initial) s (sendSetupTrace initial.rip s.regs.rsp) (sendSetup initial.rip s) ∧
      Cursor initial 34 (sendSetup initial.rip s) := by
  obtain ⟨a,ct⟩ := cur.moveAt (j := 30) entry .rdi .r15 3 rfl rfl
  obtain ⟨b,cu⟩ := ct.loadAt (j := 31) entry .rsi .rsp 0 4 rfl rfl
  obtain ⟨c,cv⟩ := cu.moveAt (j := 32) entry .rdx .r13 3 rfl rfl
  obtain ⟨d,cw⟩ := cv.moveAt (j := 33) entry .rcx .r12 3 rfl rfl
  obtain ⟨e,cz⟩ := cw.loadAt (j := 34) entry .r8 .rsp 8 5 rfl rfl
  exact ⟨a.append (b.append (c.append (d.append e))),cz⟩

end Discv5.NodesPack.X86_64
