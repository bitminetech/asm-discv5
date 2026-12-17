import Proofs.Discv5OnFindNodeX86_64Index
import Proofs.Discv5OnFindNodeX86_64Gates

namespace Discv5.OnFindNode.X86_64
open X86 Discv5.Baseline
open Discv5.NodeAdd.X86_64 (Access continuation)

set_option maxRecDepth 38000
set_option maxHeartbeats 4000000

def itemsNext (pos endAt : Address) : Site :=
  if decide (endAt.toNat ≤ pos.toNat) then 47 else 25

def itemsState (base pos endAt : Address) (s : Cpu) :=
  {s with flags := Flags.sub .q pos endAt s.flags, rip := sitePC base (itemsNext pos endAt)}

def itemsTrace (base : Address) := [event base 23,event base 24]

theorem items_run {initial s : Cpu} {pos endAt : Address} (entry : SaveEntry initial)
    (cur : Cursor initial 23 s) (count : s.regs.rbx = pos) (bound : s.regs.rbp = endAt)
    (valid : canonical (sitePC initial.rip 47) = true) :
    Replay initial.rip (continuation initial) s (itemsTrace initial.rip) (itemsState initial.rip pos endAt s) ∧
      Cursor initial (itemsNext pos endAt) (itemsState initial.rip pos endAt s) := by
  let t : Cpu := {s with flags := Flags.sub .q pos endAt s.flags, rip := sitePC initial.rip 24}
  have op : instructionAt 23 = ⟨.bin .cmp .q (.reg .rbx) (.reg .rbp),3⟩ := rfl
  have effect : step (instructionAt 23) s = t := by
    rw [op,step_cmp_reg_reg .q .rbx .rbp cur.live,cur.pc,site_add _ 23 24 _ rfl]
    simp [t,Cpu.getReg,Regs.get,count,bound,Value.trunc_q]
  have obs : observe s (instructionAt 23) = event initial.rip 23 :=
    congrArg (fun p => (⟨p,3,none,none⟩ : Access)) cur.pc
  have ct : Cursor initial 24 t := ⟨rfl,cur.live,cur.image⟩
  have test : Cc.ae.eval t.flags = decide (endAt.toNat ≤ pos.toNat) := by
    change (!(Flags.sub .q pos endAt s.flags).cf) = _
    simp [Flags.sub,Flags.subCF,Value.uval,Value.trunc_q]
    by_cases h : pos.toNat < endAt.toNat
    · simp [h,Nat.not_le_of_gt h]
    · simp [h,Nat.le_of_not_gt h]
  have path := ct.selectAt (yes := 47) (no := 25) entry 2 .ae (80) _ rfl test rfl rfl valid
  exact ⟨(cur.instruction entry effect obs).append path.1,path.2⟩

def distanceRoomNext (pos : Address) : Site :=
  if decide (16 ≤ pos.toNat) then 23 else 37

def distanceRoomState (base pos : Address) (s : Cpu) :=
  {s with flags := Flags.sub .q pos 16 s.flags, rip := sitePC base (distanceRoomNext pos)}

def distanceRoomTrace (base : Address) := [event base 35,event base 36]

theorem distanceRoom_run {initial s : Cpu} {pos : Address} (entry : SaveEntry initial)
    (cur : Cursor initial 35 s) (count : s.regs.r12 = pos)
    (valid : canonical (sitePC initial.rip 23) = true) :
    Replay initial.rip (continuation initial) s (distanceRoomTrace initial.rip) (distanceRoomState initial.rip pos s) ∧
      Cursor initial (distanceRoomNext pos) (distanceRoomState initial.rip pos s) := by
  let t : Cpu := {s with flags := Flags.sub .q pos 16 s.flags, rip := sitePC initial.rip 36}
  have op : instructionAt 35 = ⟨.bin .cmp .q (.reg .r12) (.imm 16),4⟩ := rfl
  have effect : step (instructionAt 35) s = t := by
    rw [op,step_cmp_reg_imm .q .r12 16 cur.live,cur.pc,site_add _ 35 36 _ rfl]
    simp [t,Cpu.getReg,Regs.get,count,Value.trunc_q]
  have obs : observe s (instructionAt 35) = event initial.rip 35 :=
    congrArg (fun p => (⟨p,4,none,none⟩ : Access)) cur.pc
  have ct : Cursor initial 36 t := ⟨rfl,cur.live,cur.image⟩
  have test : Cc.ae.eval t.flags = decide (16 ≤ pos.toNat) := by
    change (!(Flags.sub .q pos 16 s.flags).cf) = _
    simp [Flags.sub,Flags.subCF,Value.uval,Value.trunc_q]
    by_cases h : pos.toNat < 16
    · simp [h,Nat.not_le_of_gt h]
    · simp [h,Nat.le_of_not_gt h]
  have path := ct.selectAt (yes := 23) (no := 37) entry 2 .ae (-50) _ rfl test rfl rfl valid
  exact ⟨(cur.instruction entry effect obs).append path.1,path.2⟩

def duplicateEndNext (pos endAt : Address) : Site :=
  if decide (endAt.toNat ≤ pos.toNat) then 44 else 40

def duplicateEndState (base pos endAt : Address) (s : Cpu) :=
  {s with flags := Flags.sub .q pos endAt s.flags, rip := sitePC base (duplicateEndNext pos endAt)}

def duplicateEndTrace (base : Address) := [event base 38,event base 39]

theorem duplicateEnd_run {initial s : Cpu} {pos endAt : Address} (entry : SaveEntry initial)
    (cur : Cursor initial 38 s) (count : s.regs.rcx = pos) (bound : s.regs.r12 = endAt)
    (valid : canonical (sitePC initial.rip 44) = true) :
    Replay initial.rip (continuation initial) s (duplicateEndTrace initial.rip) (duplicateEndState initial.rip pos endAt s) ∧
      Cursor initial (duplicateEndNext pos endAt) (duplicateEndState initial.rip pos endAt s) := by
  let t : Cpu := {s with flags := Flags.sub .q pos endAt s.flags, rip := sitePC initial.rip 39}
  have op : instructionAt 38 = ⟨.bin .cmp .q (.reg .rcx) (.reg .r12),3⟩ := rfl
  have effect : step (instructionAt 38) s = t := by
    rw [op,step_cmp_reg_reg .q .rcx .r12 cur.live,cur.pc,site_add _ 38 39 _ rfl]
    simp [t,Cpu.getReg,Regs.get,count,bound,Value.trunc_q]
  have obs : observe s (instructionAt 38) = event initial.rip 38 :=
    congrArg (fun p => (⟨p,3,none,none⟩ : Access)) cur.pc
  have ct : Cursor initial 39 t := ⟨rfl,cur.live,cur.image⟩
  have test : Cc.ae.eval t.flags = decide (endAt.toNat ≤ pos.toNat) := by
    change (!(Flags.sub .q pos endAt s.flags).cf) = _
    simp [Flags.sub,Flags.subCF,Value.uval,Value.trunc_q]
    by_cases h : pos.toNat < endAt.toNat
    · simp [h,Nat.not_le_of_gt h]
    · simp [h,Nat.le_of_not_gt h]
  have path := ct.selectAt (yes := 44) (no := 40) entry 2 .ae (15) _ rfl test rfl rfl valid
  exact ⟨(cur.instruction entry effect obs).append path.1,path.2⟩

def resultsNext (pos endAt : Address) : Site :=
  if decide (endAt.toNat ≤ pos.toNat) then 82 else 51

def resultsState (base pos endAt : Address) (s : Cpu) :=
  {s with flags := Flags.sub .q pos endAt s.flags, rip := sitePC base (resultsNext pos endAt)}

def resultsTrace (base : Address) := [event base 49,event base 50]

theorem results_run {initial s : Cpu} {pos endAt : Address} (entry : SaveEntry initial)
    (cur : Cursor initial 49 s) (count : s.regs.r14 = pos) (bound : s.regs.r12 = endAt)
    (valid : canonical (sitePC initial.rip 82) = true) :
    Replay initial.rip (continuation initial) s (resultsTrace initial.rip) (resultsState initial.rip pos endAt s) ∧
      Cursor initial (resultsNext pos endAt) (resultsState initial.rip pos endAt s) := by
  let t : Cpu := {s with flags := Flags.sub .q pos endAt s.flags, rip := sitePC initial.rip 50}
  have op : instructionAt 49 = ⟨.bin .cmp .q (.reg .r14) (.reg .r12),3⟩ := rfl
  have effect : step (instructionAt 49) s = t := by
    rw [op,step_cmp_reg_reg .q .r14 .r12 cur.live,cur.pc,site_add _ 49 50 _ rfl]
    simp [t,Cpu.getReg,Regs.get,count,bound,Value.trunc_q]
  have obs : observe s (instructionAt 49) = event initial.rip 49 :=
    congrArg (fun p => (⟨p,3,none,none⟩ : Access)) cur.pc
  have ct : Cursor initial 50 t := ⟨rfl,cur.live,cur.image⟩
  have test : Cc.ae.eval t.flags = decide (endAt.toNat ≤ pos.toNat) := by
    change (!(Flags.sub .q pos endAt s.flags).cf) = _
    simp [Flags.sub,Flags.subCF,Value.uval,Value.trunc_q]
    by_cases h : pos.toNat < endAt.toNat
    · simp [h,Nat.not_le_of_gt h]
    · simp [h,Nat.le_of_not_gt h]
  have path := ct.selectAt (yes := 82) (no := 51) entry 2 .ae (127) _ rfl test rfl rfl valid
  exact ⟨(cur.instruction entry effect obs).append path.1,path.2⟩

def resultRoomNext (pos : Address) : Site :=
  if decide (16 ≤ pos.toNat) then 82 else 53

def resultRoomState (base pos : Address) (s : Cpu) :=
  {s with flags := Flags.sub .q pos 16 s.flags, rip := sitePC base (resultRoomNext pos)}

def resultRoomTrace (base : Address) := [event base 51,event base 52]

theorem resultRoom_run {initial s : Cpu} {pos : Address} (entry : SaveEntry initial)
    (cur : Cursor initial 51 s) (count : s.regs.r13 = pos)
    (valid : canonical (sitePC initial.rip 82) = true) :
    Replay initial.rip (continuation initial) s (resultRoomTrace initial.rip) (resultRoomState initial.rip pos s) ∧
      Cursor initial (resultRoomNext pos) (resultRoomState initial.rip pos s) := by
  let t : Cpu := {s with flags := Flags.sub .q pos 16 s.flags, rip := sitePC initial.rip 52}
  have op : instructionAt 51 = ⟨.bin .cmp .q (.reg .r13) (.imm 16),4⟩ := rfl
  have effect : step (instructionAt 51) s = t := by
    rw [op,step_cmp_reg_imm .q .r13 16 cur.live,cur.pc,site_add _ 51 52 _ rfl]
    simp [t,Cpu.getReg,Regs.get,count,Value.trunc_q]
  have obs : observe s (instructionAt 51) = event initial.rip 51 :=
    congrArg (fun p => (⟨p,4,none,none⟩ : Access)) cur.pc
  have ct : Cursor initial 52 t := ⟨rfl,cur.live,cur.image⟩
  have test : Cc.ae.eval t.flags = decide (16 ≤ pos.toNat) := by
    change (!(Flags.sub .q pos 16 s.flags).cf) = _
    simp [Flags.sub,Flags.subCF,Value.uval,Value.trunc_q]
    by_cases h : pos.toNat < 16
    · simp [h,Nat.not_le_of_gt h]
    · simp [h,Nat.le_of_not_gt h]
  have path := ct.selectAt (yes := 82) (no := 53) entry 2 .ae (121) _ rfl test rfl rfl valid
  exact ⟨(cur.instruction entry effect obs).append path.1,path.2⟩

def slotRoomNext (pos : Address) : Site :=
  if decide (16 ≤ pos.toNat) then 49 else 66

def slotRoomState (base pos : Address) (s : Cpu) :=
  {s with flags := Flags.sub .q pos 16 s.flags, rip := sitePC base (slotRoomNext pos)}

def slotRoomTrace (base : Address) := [event base 64,event base 65]

theorem slotRoom_run {initial s : Cpu} {pos : Address} (entry : SaveEntry initial)
    (cur : Cursor initial 64 s) (count : s.regs.r13 = pos)
    (valid : canonical (sitePC initial.rip 49) = true) :
    Replay initial.rip (continuation initial) s (slotRoomTrace initial.rip) (slotRoomState initial.rip pos s) ∧
      Cursor initial (slotRoomNext pos) (slotRoomState initial.rip pos s) := by
  let t : Cpu := {s with flags := Flags.sub .q pos 16 s.flags, rip := sitePC initial.rip 65}
  have op : instructionAt 64 = ⟨.bin .cmp .q (.reg .r13) (.imm 16),4⟩ := rfl
  have effect : step (instructionAt 64) s = t := by
    rw [op,step_cmp_reg_imm .q .r13 16 cur.live,cur.pc,site_add _ 64 65 _ rfl]
    simp [t,Cpu.getReg,Regs.get,count,Value.trunc_q]
  have obs : observe s (instructionAt 64) = event initial.rip 64 :=
    congrArg (fun p => (⟨p,4,none,none⟩ : Access)) cur.pc
  have ct : Cursor initial 65 t := ⟨rfl,cur.live,cur.image⟩
  have test : Cc.ae.eval t.flags = decide (16 ≤ pos.toNat) := by
    change (!(Flags.sub .q pos 16 s.flags).cf) = _
    simp [Flags.sub,Flags.subCF,Value.uval,Value.trunc_q]
    by_cases h : pos.toNat < 16
    · simp [h,Nat.not_le_of_gt h]
    · simp [h,Nat.le_of_not_gt h]
  have path := ct.selectAt (yes := 49) (no := 66) entry 2 .ae (-70) _ rfl test rfl rfl valid
  exact ⟨(cur.instruction entry effect obs).append path.1,path.2⟩

end Discv5.OnFindNode.X86_64
