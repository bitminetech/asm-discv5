import Proofs.Discv5OnPingARM64Read

namespace Discv5.OnPing.ARM64
open Arm64 Discv5.Baseline
open Discv5.Bucket.ARM64 (Access continuation add_imm)
open Discv5.Action.ARM64 (move_gpr)

set_option maxRecDepth 38000
set_option maxHeartbeats 4000000

open Discv5.Model.Closer.ARM64 (compareFlags compare_zero)

def addressSize (family : Address) : Address := if family = 4 then 4 else 16

def bytesCall (base family : Address) (s : State) :=
  let t := update s 1 (s.readReg64 (.gpr 20)+16) (sitePC base 21)
  let u := update t 9 family (sitePC base 22)
  let v := update u 2 4 (sitePC base 23)
  let w := update v 10 16 (sitePC base 24)
  let z := (w.setPState (compareFlags family 4)).setPC (sitePC base 25)
  let y := update z 2 (addressSize family) (sitePC base 26)
  (y.writeReg64 .lr (sitePC base 27)).setPC (childPC base .bytes)

def bytesEvents (base endpoint : Address) : List Access :=
  [mark base 20,⟨sitePC base 21,some (endpoint+8,8),none⟩,mark base 22,
   mark base 23,mark base 24,mark base 25,mark base 26]

theorem bytes_call {initial s : State} {endpoint family : Address} (entry : SaveEntry initial)
    (cur : Cursor initial 20 s) (arg : s.readReg64 (.gpr 20) = endpoint)
    (grant : s.mem.canRead (endpoint+8) 8 = true) (word : s.mem.read64 (endpoint+8) = family) :
    Replay initial.pc (continuation initial) s (bytesEvents initial.pc endpoint)
      (bytesCall initial.pc family s) := by
  let t := update s 1 (s.readReg64 (.gpr 20)+16) (sitePC initial.pc 21)
  let u := update t 9 family (sitePC initial.pc 22)
  let v := update u 2 4 (sitePC initial.pc 23)
  let w := update v 10 16 (sitePC initial.pc 24)
  let z := (w.setPState (compareFlags family 4)).setPC (sitePC initial.pc 25)
  obtain ⟨r20,ct⟩ := cur.reg (j := 21) entry 1 (s.readReg64 (.gpr 20)+16)
    (add_imm initial.pc s (.gpr 1) (.gpr 20) 16) rfl rfl
  obtain ⟨r21,cu⟩ := ct.readAt (j := 22) entry 9 20 8 endpoint family rfl rfl arg grant word
  obtain ⟨r22,cv⟩ := cu.reg (j := 23) entry 2 4 rfl rfl rfl
  obtain ⟨r23,cw⟩ := cv.reg (j := 24) entry 10 16 rfl rfl rfl
  change Cursor initial 24 w at cw
  have cmp : (program initial.pc).evalInst instructions[24]! w = z := by
    change (w.setPState (compareFlags family 4)).setPC (w.pc+4#64) = _
    rw [cw.pc,site_edge _ 24 25 _ rfl]
  have r24 := retire_at entry 24 cw.image cw.live cw.pc cmp
  change Replay _ _ _ [mark initial.pc 24] _ at r24
  have cz : Cursor initial 25 z := ⟨rfl,cur.live,cur.image⟩
  have pick : (program initial.pc).evalInst instructions[25]! z =
      (z.writeReg64 (.gpr 2) (addressSize family)).advancePC := by
    change (z.writeReg64 (.gpr 2)
      (if (compareFlags family 4).z then 4 else 16)).advancePC = _
    rw [compare_zero]
    simp [addressSize]
  obtain ⟨r25,cy⟩ := cz.reg (j := 26) entry 2 (addressSize family) pick rfl rfl
  have jump := cy.call (j := 27) entry .bytes (-13256) rfl rfl rfl
  exact r20.append (r21.append (r22.append (r23.append (r24.append (r25.append jump)))))

end Discv5.OnPing.ARM64
