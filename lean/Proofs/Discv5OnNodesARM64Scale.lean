import Proofs.Discv5OnNodesARM64ByteSteps
namespace Discv5.OnNodes.ARM64
open Arm64 Discv5.Baseline
open Discv5.Bucket.ARM64 (Access continuation add_imm)
open Discv5.Action.ARM64 (move_gpr)

set_option maxRecDepth 38000
set_option maxHeartbeats 4000000

private theorem keep {s : State} {base : Address} {i : Site} (before after : Address)
    (part : BitVec 16) (shift : Nat)
    (code : instructions[i.val]! = .moveWide .W64 .MOVK (.gpr 11) part shift)
    (atReg : s.readReg64 (.gpr 11) = before)
    (value : (before &&& (~~~(0xffff#64 <<< shift))) ||| (part.zeroExtend 64 <<< shift) = after) :
    (program base).evalInst instructions[i.val]! s = (s.writeReg64 (.gpr 11) after).advancePC := by
  rw [code]
  change (s.writeReg64 (.gpr 11) ((s.readReg64 (.gpr 11) &&& (~~~(0xffff#64 <<< shift))) |||
    (part.zeroExtend 64 <<< shift))).advancePC = _
  rw [atReg,value]

def table (base root : Address) (s : State) :=
  let t := update s 10 root (sitePC base 44)
  let u := update t 11 41392 (sitePC base 45)
  let v := update u 11 238000 (sitePC base 46)
  let w := update v 11 238000 (sitePC base 47)
  let x := update w 11 238000 (sitePC base 48)
  let y := update x 10 (root+238000) (sitePC base 49)
  y

def tableTrace (base work : Address) : List Access :=
  [⟨sitePC base 43,some (work+8#64,8),none⟩,mark base 44,mark base 45,mark base 46,mark base 47,mark base 48]

theorem table_run {initial s : State} {work root : Address}
    (entry : SaveEntry initial) (cur : Cursor initial 43 s)
    (arg : s.readReg64 (.gpr 28#5) = work)
    (grant : s.mem.canRead (work+8#64) 8 = true) (word : s.mem.read64 (work+8#64) = root) :
    Replay initial.pc (continuation initial) s (tableTrace initial.pc work) (table initial.pc root s) ∧
      Cursor initial 49 (table initial.pc root s) := by
  let t := update s 10 root (sitePC initial.pc 44)
  let u := update t 11 41392 (sitePC initial.pc 45)
  let v := update u 11 238000 (sitePC initial.pc 46)
  let w := update v 11 238000 (sitePC initial.pc 47)
  let x := update w 11 238000 (sitePC initial.pc 48)
  let y := update x 10 (root+238000) (sitePC initial.pc 49)
  let mode := AddrMode.Offset (.gpr 28) 8
  have addr : (evalAddrMode s mode).1 = work+8#64 := by
    simp [mode,evalAddrMode,arg]
  have load : (program initial.pc).evalInst instructions[43]! s = t := by
    change execInstWithSvc noSyscalls (.ldr .W64 .X64 false (.gpr 10) mode) s = _
    simp [execInstWithSvc,mode,evalAddrMode,checkAddrSPAligned,AddrMode.baseReg,
      checkRegSPAligned,MemWidth.bytes,Memory.readSized,State.writeReg,arg,grant,word]
    change update s 10 root (s.pc+4#64) = _
    rw [cur.pc,site_edge _ 43 44 4#64 rfl]
  have a := retire_at (current := s) entry 43 cur.image cur.live cur.pc load
  change Replay _ _ _ [⟨s.pc,some ((evalAddrMode s mode).1,8),none⟩] _ at a
  rw [cur.pc,addr] at a
  have ct : Cursor initial 44 t := ⟨rfl,cur.live,cur.image⟩
  obtain ⟨b,cu⟩ := ct.reg (j := 45) entry 11 41392 rfl rfl rfl
  obtain ⟨c,cv⟩ := cu.reg (j := 46) entry 11 238000
    (keep (i := 45) 41392 238000 3 16 rfl rfl rfl) rfl rfl
  obtain ⟨d,cw⟩ := cv.reg (j := 47) entry 11 238000
    (keep (i := 46) 238000 238000 0 32 rfl rfl rfl) rfl rfl
  obtain ⟨e,cx⟩ := cw.reg (j := 48) entry 11 238000
    (keep (i := 47) 238000 238000 0 48 rfl rfl rfl) rfl rfl
  obtain ⟨f,cy⟩ := cx.reg (j := 49) entry 10 (root+238000)
    (Discv5.Action.ARM64.add_gpr initial.pc x (.gpr 10) (.gpr 10) (.gpr 11)) rfl rfl
  exact ⟨a.append (b.append (c.append (d.append (e.append f)))),cy⟩

def slotOffset (j : Fin 4) : Address := BitVec.ofNat 64 (1848*j.val)

theorem address_sum (root : Address) (j : Fin 4) :
    root + 238000 + slotOffset j = root + BitVec.ofNat 64 (238000+1848*j.val) := by
  rw [slotOffset,BitVec.ofNat_add,← BitVec.add_assoc]
  rfl

def scaled (base : Address) (j : Fin 4) (s : State) :=
  let t := update s 10 1848 (sitePC base 42)
  update t 9 (slotOffset j) (sitePC base 43)

theorem scale_run {initial s : State} {j : Fin 4} (entry : SaveEntry initial)
    (cur : Cursor initial 41 s) (arg : s.readReg64 (.gpr 9) = BitVec.ofNat 64 j.val) :
    Replay initial.pc (continuation initial) s [mark initial.pc 41,mark initial.pc 42]
      (scaled initial.pc j s) ∧ Cursor initial 43 (scaled initial.pc j s) := by
  let t := update s 10 1848 (sitePC initial.pc 42)
  obtain ⟨a,ct⟩ := cur.reg (j := 42) entry 10 1848 rfl rfl rfl
  have value : t.readReg64 (.gpr 9) * t.readReg64 (.gpr 10) = slotOffset j := by
    change s.readReg64 (.gpr 9) * 1848#64 = _
    rw [arg,slotOffset,Nat.mul_comm,BitVec.ofNat_mul]
  refine ⟨a.append ?_,rfl,cur.live,cur.image⟩
  apply (ct.reg (j := 43) entry 9 (slotOffset j) _ rfl rfl).1
  change execInstWithSvc noSyscalls (.dataProc3 .W64 .MADD (.gpr 9) (.gpr 9) (.gpr 10) .xzr) t =
    (t.writeReg64 (.gpr 9) (slotOffset j)).advancePC
  rw [← value]
  simp [execInstWithSvc,State.readReg64,State.writeReg,State.advancePC]

theorem locate_run {initial s : State} {root : Address} {j : Fin 4} (entry : SaveEntry initial)
    (cur : Cursor initial 49 s)
    (ptr : s.readReg64 (.gpr 10) = root+238000) (idx : s.readReg64 (.gpr 9) = slotOffset j) :
    let t := update s 23 (root + BitVec.ofNat 64 (238000+1848*j.val)) (sitePC initial.pc 50)
    Replay initial.pc (continuation initial) s [mark initial.pc 49] t ∧ Cursor initial 50 t := by
  dsimp only
  rw [← address_sum,← ptr,← idx]
  exact cur.reg (j := 50) entry 23 _
    (Discv5.Action.ARM64.add_gpr initial.pc s (.gpr 23) (.gpr 10) (.gpr 9)) rfl rfl
end Discv5.OnNodes.ARM64
