import Proofs.Discv5NodeRemoveARM64Memory
import Proofs.Discv5RequestStartARM64Narrow

namespace Discv5.RequestStart.ARM64
open Arm64 Discv5.Baseline
open Discv5.Bucket.ARM64 (Access continuation add_imm)
open Discv5.Action.ARM64 (move_gpr)

set_option maxRecDepth 38000
set_option maxHeartbeats 4000000

def typedTrace (base slot : Address) : List Access :=
  [mark base 38,
   ⟨sitePC base 39,none,some (slot+124,1)⟩,
   ⟨sitePC base 40,none,some (slot+125,1)⟩,
   mark base 41,
   ⟨sitePC base 42,none,some (slot+126,1)⟩,
   mark base 43,
   ⟨sitePC base 44,none,some (slot+127,1)⟩]

def typed (base slot kind : Address) (s : State) :=
  let t := update s 9 1 (sitePC base 39)
  let u := written t (t.mem.write8 (slot+124) ((1#64).truncate 8)) (sitePC base 40)
  let v := written u (u.mem.write8 (slot+125) (kind.truncate 8)) (sitePC base 41)
  let w := update v 9 (kind >>> 8) (sitePC base 42)
  let x := written w (w.mem.write8 (slot+126) ((kind >>> 8).truncate 8)) (sitePC base 43)
  let y := update x 9 (kind >>> 16) (sitePC base 44)
  let z := written y (y.mem.write8 (slot+127) ((kind >>> 16).truncate 8)) (sitePC base 45)
  z

def typedLoaded (base slot kind : Address) (s : State) : Prop :=
  let t := update s 9 1 (sitePC base 39)
  let u := written t (t.mem.write8 (slot+124) ((1#64).truncate 8)) (sitePC base 40)
  let v := written u (u.mem.write8 (slot+125) (kind.truncate 8)) (sitePC base 41)
  let w := update v 9 (kind >>> 8) (sitePC base 42)
  let x := written w (w.mem.write8 (slot+126) ((kind >>> 8).truncate 8)) (sitePC base 43)
  let y := update x 9 (kind >>> 16) (sitePC base 44)
  let z := written y (y.mem.write8 (slot+127) ((kind >>> 16).truncate 8)) (sitePC base 45)
  ImageLoaded base u.mem ∧
  ImageLoaded base v.mem ∧
  ImageLoaded base x.mem ∧
  ImageLoaded base z.mem

theorem typed_run {initial s : State} {slot kind : Address}
    (entry : SaveEntry initial) (cur : Cursor initial 38 s)
    (dst : s.readReg64 (.gpr 23) = slot)
    (arg_kind : s.readReg64 (.gpr 20) = kind)
    (write1 : s.mem.canWrite (slot+124) 1 = true)
    (write2 : s.mem.canWrite (slot+125) 1 = true)
    (write4 : s.mem.canWrite (slot+126) 1 = true)
    (write6 : s.mem.canWrite (slot+127) 1 = true)
    (images : typedLoaded initial.pc slot kind s) :
    Replay initial.pc (continuation initial) s (typedTrace initial.pc slot) (typed initial.pc slot kind s) ∧
      Cursor initial 45 (typed initial.pc slot kind s) := by
  let t := update s 9 1 (sitePC initial.pc 39)
  let u := written t (t.mem.write8 (slot+124) ((1#64).truncate 8)) (sitePC initial.pc 40)
  let v := written u (u.mem.write8 (slot+125) (kind.truncate 8)) (sitePC initial.pc 41)
  let w := update v 9 (kind >>> 8) (sitePC initial.pc 42)
  let x := written w (w.mem.write8 (slot+126) ((kind >>> 8).truncate 8)) (sitePC initial.pc 43)
  let y := update x 9 (kind >>> 16) (sitePC initial.pc 44)
  let z := written y (y.mem.write8 (slot+127) ((kind >>> 16).truncate 8)) (sitePC initial.pc 45)
  obtain ⟨im1,im2,im4,im6⟩ := images
  obtain ⟨r0,ct⟩ := cur.reg (j := 39) entry 9 1 rfl rfl rfl
  change Cursor initial 39 t at ct
  obtain ⟨r1,cu⟩ := ct.write8 (j := 40) entry 9 124 (slot+124) 1
    (congrArg (· + 124) dst) rfl rfl rfl write1 im1
  change Cursor initial 40 u at cu
  obtain ⟨r2,cv⟩ := cu.write8 (j := 41) entry 20 125 (slot+125) kind
    (congrArg (· + 125) dst) arg_kind rfl rfl
      (by
        change (s.mem.write8 (slot+124) ((1#64).truncate 8)).canWrite (slot+125) 1 = true
        simpa only [Discv5.Model.NodeRemove.ARM64.write8_canWrite] using write2) im2
  change Cursor initial 41 v at cv
  have shift3 : (program initial.pc).evalInst instructions[41]! v =
      (v.writeReg64 (.gpr 9) (kind >>> 8)).advancePC := by
    rw [← arg_kind]
    rfl
  obtain ⟨r3,cw⟩ := cv.reg (j := 42) entry 9 (kind >>> 8) shift3 rfl rfl
  change Cursor initial 42 w at cw
  obtain ⟨r4,cx⟩ := cw.write8 (j := 43) entry 9 126 (slot+126) (kind >>> 8)
    (congrArg (· + 126) dst) rfl rfl rfl
      (by
        change ((s.mem.write8 (slot+124) ((1#64).truncate 8)).write8 (slot+125) (kind.truncate 8)).canWrite (slot+126) 1 = true
        simpa only [Discv5.Model.NodeRemove.ARM64.write8_canWrite] using write4) im4
  change Cursor initial 43 x at cx
  have shift5 : (program initial.pc).evalInst instructions[43]! x =
      (x.writeReg64 (.gpr 9) (kind >>> 16)).advancePC := by
    rw [← arg_kind]
    rfl
  obtain ⟨r5,cy⟩ := cx.reg (j := 44) entry 9 (kind >>> 16) shift5 rfl rfl
  change Cursor initial 44 y at cy
  obtain ⟨r6,cz⟩ := cy.write8 (j := 45) entry 9 127 (slot+127) (kind >>> 16)
    (congrArg (· + 127) dst) rfl rfl rfl
      (by
        change (((s.mem.write8 (slot+124) ((1#64).truncate 8)).write8 (slot+125) (kind.truncate 8)).write8 (slot+126) ((kind >>> 8).truncate 8)).canWrite (slot+127) 1 = true
        simpa only [Discv5.Model.NodeRemove.ARM64.write8_canWrite] using write6) im6
  change Cursor initial 45 z at cz
  exact ⟨r0.append (r1.append (r2.append (r3.append (r4.append (r5.append (r6)))))),cz⟩

end Discv5.RequestStart.ARM64
