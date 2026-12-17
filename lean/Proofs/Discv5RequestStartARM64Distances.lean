import Proofs.Discv5NodeRemoveARM64Memory
import Proofs.Discv5RequestStartARM64Kind

namespace Discv5.RequestStart.ARM64
open Arm64 Discv5.Baseline
open Discv5.Bucket.ARM64 (Access continuation add_imm)
open Discv5.Action.ARM64 (move_gpr)

set_option maxRecDepth 38000
set_option maxHeartbeats 4000000

def packedTrace (base slot : Address) : List Access :=
  [⟨sitePC base 48,none,some (slot+136,1)⟩,
   ⟨sitePC base 49,none,some (slot+140,4)⟩,
   mark base 50,
   ⟨sitePC base 51,none,some (slot+144,2)⟩]

def packed (base slot count dist : Address) (s : State) :=
  let t := written s (s.mem.write8 (slot+136) (count.truncate 8)) (sitePC base 49)
  let u := written t (t.mem.write32 (slot+140) (dist.truncate 32)) (sitePC base 50)
  let v := update u 9 (dist >>> 32) (sitePC base 51)
  let w := written v (v.mem.write16 (slot+144) ((dist >>> 32).truncate 16)) (sitePC base 52)
  w

def packedLoaded (base slot count dist : Address) (s : State) : Prop :=
  let t := written s (s.mem.write8 (slot+136) (count.truncate 8)) (sitePC base 49)
  let u := written t (t.mem.write32 (slot+140) (dist.truncate 32)) (sitePC base 50)
  let v := update u 9 (dist >>> 32) (sitePC base 51)
  let w := written v (v.mem.write16 (slot+144) ((dist >>> 32).truncate 16)) (sitePC base 52)
  ImageLoaded base t.mem ∧
  ImageLoaded base u.mem ∧
  ImageLoaded base w.mem

theorem packed_run {initial s : State} {slot count dist : Address}
    (entry : SaveEntry initial) (cur : Cursor initial 48 s)
    (dst : s.readReg64 (.gpr 23) = slot)
    (arg_count : s.readReg64 (.gpr 21) = count)
    (arg_dist : s.readReg64 (.gpr 22) = dist)
    (write0 : s.mem.canWrite (slot+136) 1 = true)
    (write1 : s.mem.canWrite (slot+140) 4 = true)
    (write3 : s.mem.canWrite (slot+144) 2 = true)
    (images : packedLoaded initial.pc slot count dist s) :
    Replay initial.pc (continuation initial) s (packedTrace initial.pc slot) (packed initial.pc slot count dist s) ∧
      Cursor initial 52 (packed initial.pc slot count dist s) := by
  let t := written s (s.mem.write8 (slot+136) (count.truncate 8)) (sitePC initial.pc 49)
  let u := written t (t.mem.write32 (slot+140) (dist.truncate 32)) (sitePC initial.pc 50)
  let v := update u 9 (dist >>> 32) (sitePC initial.pc 51)
  let w := written v (v.mem.write16 (slot+144) ((dist >>> 32).truncate 16)) (sitePC initial.pc 52)
  obtain ⟨im0,im1,im3⟩ := images
  obtain ⟨r0,ct⟩ := cur.write8 (j := 49) entry 21 136 (slot+136) count
    (congrArg (· + 136) dst) arg_count rfl rfl write0 im0
  change Cursor initial 49 t at ct
  obtain ⟨r1,cu⟩ := ct.write32 (j := 50) entry 22 140 (slot+140) dist
    (congrArg (· + 140) dst) arg_dist rfl rfl
      (by
        change (s.mem.write8 (slot+136) (count.truncate 8)).canWrite (slot+140) 4 = true
        simpa only [Discv5.Model.NodeRemove.ARM64.write8_canWrite] using write1) im1
  change Cursor initial 50 u at cu
  have shift2 : (program initial.pc).evalInst instructions[50]! u =
      (u.writeReg64 (.gpr 9) (dist >>> 32)).advancePC := by
    rw [← arg_dist]
    rfl
  obtain ⟨r2,cv⟩ := cu.reg (j := 51) entry 9 (dist >>> 32) shift2 rfl rfl
  change Cursor initial 51 v at cv
  obtain ⟨r3,cw⟩ := cv.write16 (j := 52) entry 9 144 (slot+144) (dist >>> 32)
    (congrArg (· + 144) dst) rfl rfl rfl
      (by
        change ((s.mem.write8 (slot+136) (count.truncate 8)).write32 (slot+140) (dist.truncate 32)).canWrite (slot+144) 2 = true
        rw [Discv5.ENREndpoint.ARM64.write32_bytes,Memory.canWrite,Discv5.Copy.ARM64.writeBytes_allPerm,← Memory.canWrite]
        simpa only [Discv5.Model.NodeRemove.ARM64.write8_canWrite] using write3) im3
  change Cursor initial 52 w at cw
  exact ⟨r0.append (r1.append (r2.append (r3))),cw⟩

end Discv5.RequestStart.ARM64
