import Proofs.Discv5RequestStartX86_64Calls

namespace Discv5.RequestStart.X86_64
open X86 Discv5.Baseline
open Discv5.NodeAdd.X86_64 (Access continuation)

set_option maxRecDepth 38000
set_option maxHeartbeats 4000000

variable {s t : Cpu}
variable {base stop : Address} {u : Cpu} {xs ys : List Access}

theorem Replay.segment_unique (left : Replay base stop s xs t)
    (right : Replay base stop s ys u) (size : xs.length = ys.length) : t = u ∧ xs = ys := by
  induction left generalizing ys with
  | done =>
    cases right with
    | done => exact ⟨rfl,rfl⟩
    | next => simp at size
  | next _ _ fetch _ ih =>
    cases right with
    | done => simp at size
    | next _ _ fetch' tail =>
      rw [fetch] at fetch'
      cases fetch'
      have h := ih tail (Nat.succ.inj size)
      exact ⟨h.1,congrArg (_ :: ·) h.2⟩

variable {initial s : Cpu}

def setupCall (base : Address) (s : Cpu) :=
  let t := movePC s .r15 (s.regs.rdi) (sitePC base 8)
  let u := movePC t .rbx (t.regs.rsi) (sitePC base 9)
  let v := movePC u .rbp (u.regs.rdx) (sitePC base 10)
  let w := movePC v .r12 (v.regs.rcx) (sitePC base 11)
  let z := movePC w .r13 (w.regs.r8) (sitePC base 12)
  z

def setupEvents (base : Address) : List Access :=
  [event base 7,event base 8,event base 9,event base 10,event base 11]

theorem setup_call (entry : SaveEntry initial) (cur : Cursor initial 7 s) :
    Replay initial.rip (continuation initial) s (setupEvents initial.rip) (setupCall initial.rip s) := by
  obtain ⟨r0,c1⟩ := cur.moveAt (j := 8) entry .r15 .rdi 3 rfl rfl
  obtain ⟨r1,c2⟩ := c1.moveAt (j := 9) entry .rbx .rsi 3 rfl rfl
  obtain ⟨r2,c3⟩ := c2.moveAt (j := 10) entry .rbp .rdx 3 rfl rfl
  obtain ⟨r3,c4⟩ := c3.moveAt (j := 11) entry .r12 .rcx 3 rfl rfl
  obtain ⟨r4,c5⟩ := c4.moveAt (j := 12) entry .r13 .r8 3 rfl rfl
  exact r0.append (r1.append (r2.append (r3.append (r4))))

end Discv5.RequestStart.X86_64
