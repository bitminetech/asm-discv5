import Proofs.Discv5RequestStartX86_64Narrow

namespace Discv5.RequestStart.X86_64
open X86 Discv5.Baseline
open Discv5.NodeAdd.X86_64 (Access continuation)

set_option maxRecDepth 38000
set_option maxHeartbeats 4000000

def typedTrace (base slot : Address) : List Access :=
  [⟨sitePC base 34,5,none,some (slot+124,1)⟩,
   ⟨sitePC base 35,4,none,some (slot+125,1)⟩,
   event base 36,
   event base 37,
   ⟨sitePC base 38,4,none,some (slot+126,1)⟩,
   event base 39,
   ⟨sitePC base 40,4,none,some (slot+127,1)⟩]

def typed (base slot kind : Address) (s : Cpu) :=
  let t := written s .b (slot+124) 1 (sitePC base 35)
  let u := written t .b (slot+125) (Value.trunc .b kind) (sitePC base 36)
  let v := movePC u .rax kind (sitePC base 37)
  let w := shifted v 8 (sitePC base 38)
  let x := written w .b (slot+126) (Value.trunc .b (kind >>> 8)) (sitePC base 39)
  let y := shifted x 8 (sitePC base 40)
  let z := written y .b (slot+127) (Value.trunc .b (kind >>> 8 >>> 8)) (sitePC base 41)
  z

theorem typed_run {initial s : Cpu} {slot kind : Address}
    (entry : SaveEntry initial) (cur : Cursor initial 34 s)
    (dst : s.regs.r14 = slot)
    (arg_kind : s.regs.rbp = kind)
    (away0 : ∀ z < 1, ¬(callerCode initial).Contains (slot+124 + BitVec.ofNat 64 z))
    (away1 : ∀ z < 1, ¬(callerCode initial).Contains (slot+125 + BitVec.ofNat 64 z))
    (away4 : ∀ z < 1, ¬(callerCode initial).Contains (slot+126 + BitVec.ofNat 64 z))
    (away6 : ∀ z < 1, ¬(callerCode initial).Contains (slot+127 + BitVec.ofNat 64 z)) :
    Replay initial.rip (continuation initial) s (typedTrace initial.rip slot) (typed initial.rip slot kind s) ∧
      Cursor initial 41 (typed initial.rip slot kind s) := by
  let t := written s .b (slot+124) 1 (sitePC initial.rip 35)
  let u := written t .b (slot+125) (Value.trunc .b kind) (sitePC initial.rip 36)
  let v := movePC u .rax kind (sitePC initial.rip 37)
  let w := shifted v 8 (sitePC initial.rip 38)
  let x := written w .b (slot+126) (Value.trunc .b (kind >>> 8)) (sitePC initial.rip 39)
  let y := shifted x 8 (sitePC initial.rip 40)
  let z := written y .b (slot+127) (Value.trunc .b (kind >>> 8 >>> 8)) (sitePC initial.rip 41)
  obtain ⟨r0,ct⟩ := cur.markWaiting entry slot dst away0
  change Cursor initial 35 t at ct
  obtain ⟨r1,cu⟩ := ct.writeSmall (j := 36) entry .b .rbp 125 (slot+125) kind 4
    (congrArg (· + 125) dst) arg_kind rfl rfl away1
  change Cursor initial 36 u at cu
  have move := cu.moveAt (j := 37) entry .rax .rbp 3 rfl rfl
  dsimp only at move
  have source : u.regs.get .rbp = kind := arg_kind
  change Replay _ _ _ _ (movePC u .rax (u.regs.get .rbp) _) ∧ Cursor _ _ (movePC u .rax (u.regs.get .rbp) _) at move
  rw [source] at move
  obtain ⟨r2,cv⟩ := move
  change Cursor initial 37 v at cv
  obtain ⟨r3,cw⟩ := cv.shr (j := 38) entry 8 rfl (by decide) rfl
  change Cursor initial 38 w at cw
  obtain ⟨r4,cx⟩ := cw.writeSmall (j := 39) entry .b .rax 126 (slot+126) (kind >>> 8) 4
    (congrArg (· + 126) dst) rfl rfl rfl away4
  change Cursor initial 39 x at cx
  obtain ⟨r5,cy⟩ := cx.shr (j := 40) entry 8 rfl (by decide) rfl
  change Cursor initial 40 y at cy
  obtain ⟨r6,cz⟩ := cy.writeSmall (j := 41) entry .b .rax 127 (slot+127) (kind >>> 8 >>> 8) 4
    (congrArg (· + 127) dst) rfl rfl rfl away6
  change Cursor initial 41 z at cz
  exact ⟨r0.append (r1.append (r2.append (r3.append (r4.append (r5.append (r6)))))),cz⟩

end Discv5.RequestStart.X86_64
