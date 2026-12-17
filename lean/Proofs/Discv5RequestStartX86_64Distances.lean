import Proofs.Discv5RequestStartX86_64Kind

namespace Discv5.RequestStart.X86_64
open X86 Discv5.Baseline
open Discv5.NodeAdd.X86_64 (Access continuation)

set_option maxRecDepth 38000
set_option maxHeartbeats 4000000

def packedTrace (base slot : Address) : List Access :=
  [⟨sitePC base 44,7,none,some (slot+136,1)⟩,
   ⟨sitePC base 45,7,none,some (slot+140,4)⟩,
   event base 46,
   event base 47,
   ⟨sitePC base 48,8,none,some (slot+144,2)⟩]

def packed (base slot count dist : Address) (s : Cpu) :=
  let t := written s .b (slot+136) (Value.trunc .b count) (sitePC base 45)
  let u := written t .d (slot+140) (Value.trunc .d dist) (sitePC base 46)
  let v := movePC u .rax dist (sitePC base 47)
  let w := shifted v 32 (sitePC base 48)
  let x := written w .w (slot+144) (Value.trunc .w (dist >>> 32)) (sitePC base 49)
  x

theorem packed_run {initial s : Cpu} {slot count dist : Address}
    (entry : SaveEntry initial) (cur : Cursor initial 44 s)
    (dst : s.regs.r14 = slot)
    (arg_count : s.regs.r12 = count)
    (arg_dist : s.regs.r13 = dist)
    (away0 : ∀ z < 1, ¬(callerCode initial).Contains (slot+136 + BitVec.ofNat 64 z))
    (away1 : ∀ z < 4, ¬(callerCode initial).Contains (slot+140 + BitVec.ofNat 64 z))
    (away4 : ∀ z < 2, ¬(callerCode initial).Contains (slot+144 + BitVec.ofNat 64 z)) :
    Replay initial.rip (continuation initial) s (packedTrace initial.rip slot) (packed initial.rip slot count dist s) ∧
      Cursor initial 49 (packed initial.rip slot count dist s) := by
  let t := written s .b (slot+136) (Value.trunc .b count) (sitePC initial.rip 45)
  let u := written t .d (slot+140) (Value.trunc .d dist) (sitePC initial.rip 46)
  let v := movePC u .rax dist (sitePC initial.rip 47)
  let w := shifted v 32 (sitePC initial.rip 48)
  let x := written w .w (slot+144) (Value.trunc .w (dist >>> 32)) (sitePC initial.rip 49)
  obtain ⟨r0,ct⟩ := cur.writeSmall (j := 45) entry .b .r12 136 (slot+136) count 7
    (congrArg (· + 136) dst) arg_count rfl rfl away0
  change Cursor initial 45 t at ct
  obtain ⟨r1,cu⟩ := ct.writeSmall (j := 46) entry .d .r13 140 (slot+140) dist 7
    (congrArg (· + 140) dst) arg_dist rfl rfl away1
  change Cursor initial 46 u at cu
  have move := cu.moveAt (j := 47) entry .rax .r13 3 rfl rfl
  dsimp only at move
  have source : u.regs.get .r13 = dist := arg_dist
  change Replay _ _ _ _ (movePC u .rax (u.regs.get .r13) _) ∧ Cursor _ _ (movePC u .rax (u.regs.get .r13) _) at move
  rw [source] at move
  obtain ⟨r2,cv⟩ := move
  change Cursor initial 47 v at cv
  obtain ⟨r3,cw⟩ := cv.shr (j := 48) entry 32 rfl (by decide) rfl
  change Cursor initial 48 w at cw
  obtain ⟨r4,cx⟩ := cw.writeSmall (j := 49) entry .w .rax 144 (slot+144) (dist >>> 32) 8
    (congrArg (· + 144) dst) rfl rfl rfl away4
  change Cursor initial 49 x at cx
  exact ⟨r0.append (r1.append (r2.append (r3.append (r4)))),cx⟩

end Discv5.RequestStart.X86_64
