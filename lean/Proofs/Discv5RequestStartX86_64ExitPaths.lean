import Proofs.Discv5RequestStartX86_64Marker

namespace Discv5.RequestStart.X86_64
open X86 Discv5.Baseline
open Discv5.NodeAdd.X86_64 (Access continuation)

set_option maxRecDepth 38000
set_option maxHeartbeats 4000000

open Discv5.ChallengeFind.X86_64 (zeroRegister increment)

theorem Cursor.zeroAt {initial s : Cpu} {i j : Site} (entry : SaveEntry initial)
    (start : Cursor initial i s) (r : GPR) (len : Nat)
    (op : instructionAt i = ⟨.bin .xor .d (.reg r) (.reg r), len⟩)
    (next : BitVec.ofNat 64 offsets[i.val]! + BitVec.ofNat 64 len = BitVec.ofNat 64 offsets[j.val]!) :
    let t := zeroRegister s r (sitePC initial.rip j)
    Replay initial.rip (continuation initial) s [event initial.rip i] t ∧ Cursor initial j t := by
  dsimp only
  refine ⟨start.instruction entry ?_ ?_,rfl,start.live,start.image⟩
  · rw [op, step_xor_reg_reg .d r r start.live, start.pc, site_add _ i j _ next]
    simp [zeroRegister, Value.trunc, Value.writeView, Cpu.getReg]
  · unfold event
    rw [op]
    exact congrArg (fun p => (⟨p, len, none, none⟩ : Access)) start.pc

def fullTrace (base : Address) := [event base 20,event base 21]
def full (base : Address) (s : Cpu) := zeroRegister s .rax (sitePC base 61)
def found (base : Address) (s : Cpu) := movePC s .rax s.regs.r14 (sitePC base 61)

theorem full_run {initial s : Cpu} (entry : SaveEntry initial) (cur : Cursor initial 20 s)
    (valid : canonical (sitePC initial.rip 61) = true) :
    Replay initial.rip (continuation initial) s (fullTrace initial.rip) (full initial.rip s) ∧
      Cursor initial 61 (full initial.rip s) := by
  let t := zeroRegister s .rax (sitePC initial.rip 21)
  obtain ⟨a,ct⟩ := cur.zeroAt (j := 21) entry .rax 2 rfl rfl
  change Cursor initial 21 t at ct
  have jump : step (instructionAt 21) t = full initial.rip s := by
    have eq : t.rip + BitVec.ofNat 64 5 + 174 = sitePC initial.rip 61 := by
      rw [ct.pc,BitVec.add_assoc,site_add _ 21 61 _ rfl]
    change step ⟨.jmp (.rel 174),5⟩ t = _
    rw [step_jmp_rel 174 ct.live (by rw [eq]; exact valid),eq]
    rfl
  have b := ct.instruction entry jump
    (show observe t (instructionAt 21) = event initial.rip 21 from rfl)
  exact ⟨a.append b,rfl,cur.live,cur.image⟩

theorem found_run {initial s : Cpu} (entry : SaveEntry initial) (cur : Cursor initial 60 s) :
    Replay initial.rip (continuation initial) s [event initial.rip 60] (found initial.rip s) ∧
      Cursor initial 61 (found initial.rip s) :=
  cur.moveAt (j := 61) entry .rax .r14 3 rfl rfl

end Discv5.RequestStart.X86_64
