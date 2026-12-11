import Proofs.Discv5ShellNowARM64SystemSaved

namespace Discv5.ShellNow.ARM64.System

open Arm64 Discv5.Baseline
open Discv5.Bucket.ARM64 (loadPair load_offset saveOrder savedBytes slot_second sp_aligned)

set_option maxRecDepth 7500
set_option maxHeartbeats 3000000

def popPair (s u : State) (k : Nat) : State :=
  ((u.writeReg64 (saveOrder k).1 (s.readReg64 (saveOrder k).1)).writeReg64
    (saveOrder k).2 (s.readReg64 (saveOrder k).2)).advancePC

def popFinal (s u : State) : State :=
  (((u.writeReg64 .sp s.sp).writeReg64 (.gpr 29) (s.readReg64 (.gpr 29))).writeReg64
    .lr (continuation s)).advancePC

def returned (s u : State) : State := (popFinal s u).setPC (continuation s)

structure Restoring (target : Target) (value : Address) (s u : State) : Prop where
  memory : u.mem = restoreMem target s value
  stackPointer : u.sp = stack s
  running : u.status = .Running

theorem starting {target : Target} {api : Address} {s : State} (c : Completion)
    (entry : Entry target api s) : Restoring target c.value s (summary target api c s) := by
  obtain ⟨m, sp, live⟩ := start_restore c entry
  exact ⟨m,sp,live⟩

theorem pop_keeps {target : Target} {value : Address} {s u : State} (state : Restoring target value s u) {k : Nat} (lo : 0 < k) (hi : k < 4) :
    Restoring target value s (popPair s u k) := by
  have ks : k = 1 ∨ k = 2 ∨ k = 3 := by omega
  rcases ks with rfl | rfl | rfl <;> exact ⟨state.memory,state.stackPointer,state.running⟩

theorem pop_step {target : Target} {api : Address} {c : Completion} {s u : State}
    (entry : Entry target api s) (state : Restoring target c.value s u) (site : Fin (words target).length) (k : Nat)
    (bound : k < 4) (pc : u.pc = sitePC s.pc site.val)
    (enc : (instructions target)[site.val]! = .ldp .W64 false (saveOrder k).1 (saveOrder k).2
      (.Offset .sp (BitVec.ofNat 64 (16*k)))) :
    Segment target s.pc api (continuation s) c u
      [⟨sitePC s.pc site.val, some (Discv5.Bucket.ARM64.slot (stack s) (2*k),16), none, none⟩] (popPair s u k) := by
  have align : u.spAligned = true := sp_aligned (by rw [state.stackPointer]; exact stack_aligned entry)
  have off : u.sp + BitVec.ofNat 64 (16*k) = Discv5.Bucket.ARM64.slot (stack s) (2*k) := by
    rw [state.stackPointer, Discv5.Bucket.ARM64.slot, show 16*k = 8*(2*k) by omega]
  have left : u.mem.canRead (u.sp + BitVec.ofNat 64 (16*k)) 8 = true := by
    rw [state.memory, state.stackPointer]
    exact restore_read entry c.value (16*k) 8 (by omega)
  have right : u.mem.canRead (u.sp + BitVec.ofNat 64 (16*k) + 8) 8 = true := by
    rw [state.memory, state.stackPointer, BitVec.add_assoc,
      show (8 : Address) = BitVec.ofNat 64 8 from rfl, ← BitVec.ofNat_add]
    exact restore_read entry c.value (16*k+8) 8 (by omega)
  have done : (program target s.pc).evalInst (instructions target)[site.val]! u = popPair s u k := by
    rw [enc]
    have executed : (program target s.pc).evalInst (.ldp .W64 false (saveOrder k).1 (saveOrder k).2
        (.Offset .sp (BitVec.ofNat 64 (16*k)))) u =
        (loadPair u (u.sp + BitVec.ofNat 64 (16*k)) (saveOrder k).1 (saveOrder k).2).advancePC :=
      load_offset s.pc u _ _ _ align left right
    rw [executed, off]
    obtain ⟨a,b⟩ := saved_values s bound
    unfold loadPair
    rw [state.memory, show Discv5.Bucket.ARM64.slot (stack s) (2*k) + (8 : Address) =
      Discv5.Bucket.ARM64.slot (stack s) (2*k+1) from slot_second (stack s) k,
      show (restoreMem target s c.value).read64 (Discv5.Bucket.ARM64.slot (stack s) (2*k)) =
        (saveMem s).read64 (Discv5.Bucket.ARM64.slot (stack s) (2*k)) from restore_read64 entry _ _ (by omega),
      show (restoreMem target s c.value).read64 (Discv5.Bucket.ARM64.slot (stack s) (2*k+1)) =
        (saveMem s).read64 (Discv5.Bucket.ARM64.slot (stack s) (2*k+1)) from restore_read64 entry _ _ (by omega), a, b]
    rfl
  have frame : Frame s u.mem target := by rw [state.memory]; exact restore_frame target s c.value
  have edge := main_step (c := c) entry site pc state.running frame done
  rw [enc] at edge
  change Segment target s.pc api (continuation s) c u
    [⟨u.pc, some (u.sp + BitVec.ofNat 64 (16*k),16), none, none⟩] (popPair s u k) at edge
  rw [pc, off] at edge
  exact edge

private theorem final_pair {target : Target} {api : Address} {s u : State} {value : Address}
    (entry : Entry target api s) (state : Restoring target value s u) :
    (program target s.pc).evalInst (.ldp .W64 false (.gpr 29) .lr (.PostIndex .sp 64)) u = popFinal s u := by
  have align : u.spAligned = true := sp_aligned (by rw [state.stackPointer]; exact stack_aligned entry)
  have left : u.mem.canRead u.sp 8 = true := by
    rw [state.memory, state.stackPointer]
    simpa only [BitVec.add_zero] using restore_read entry value 0 8 (by decide)
  have right : u.mem.canRead (u.sp + 8) 8 = true := by
    rw [state.memory, state.stackPointer]
    exact restore_read entry value 8 8 (by decide)
  change (if !u.spAligned then _ else _) = _
  rw [align]
  change (if !(u.mem.canRead u.sp 8 && u.mem.canRead (u.sp + 8) 8)
    then u.setStatus (.Exception "permission fault")
    else ((loadPair (u.writeReg64 .sp (u.sp + 64)) u.sp (.gpr 29) .lr).advancePC)) = _
  rw [left, right]
  change ((loadPair (u.writeReg64 .sp (u.sp + 64)) u.sp (.gpr 29) .lr).advancePC) = _
  have restoredSP : u.sp + 64 = s.sp := by
    rw [state.stackPointer]
    exact BitVec.sub_add_cancel _ _
  have words := saved_values s (k := 0) (by decide)
  have a : (saveMem s).read64 (stack s) = s.readReg64 (.gpr 29) := by
    simpa only [Discv5.Bucket.ARM64.slot, Nat.mul_zero, BitVec.add_zero, saveOrder] using words.1
  have b : (saveMem s).read64 (stack s + 8) = continuation s := words.2
  rw [restoredSP]
  unfold loadPair
  change (((u.writeReg64 .sp s.sp).writeReg64 (.gpr 29) (u.mem.read64 u.sp)).writeReg64 .lr
    (u.mem.read64 (u.sp + 8))).advancePC = _
  rw [state.memory, state.stackPointer,
    show (restoreMem target s value).read64 (stack s) = (saveMem s).read64 (stack s) by
      simpa only [BitVec.add_zero] using restore_read64 entry value 0 (by decide),
    show (restoreMem target s value).read64 (stack s + 8) = (saveMem s).read64 (stack s + 8) from
      restore_read64 entry value 8 (by decide), a, b]
  rfl

def epilogueTrace (target : Target) (s : State) : List Observation :=
  let start := leaveSite target
  [⟨sitePC s.pc start, some (Discv5.Bucket.ARM64.slot (stack s) 6,16), none, none⟩,
   ⟨sitePC s.pc (start+1), some (Discv5.Bucket.ARM64.slot (stack s) 4,16), none, none⟩,
   ⟨sitePC s.pc (start+2), some (Discv5.Bucket.ARM64.slot (stack s) 2,16), none, none⟩,
   ⟨sitePC s.pc (start+3), some (stack s,16), none, none⟩,
   ⟨sitePC s.pc (start+4), none, none, none⟩]

def epilogueState (target : Target) (api : Address) (c : Completion) (s : State) : State :=
  returned s (popPair s (popPair s (popPair s (summary target api c s) 3) 2) 1)

theorem epilogue {target : Target} {api : Address} {s : State} (c : Completion)
    (entry : Entry target api s) :
    Segment target s.pc api (continuation s) c (summary target api c s) (epilogueTrace target s)
      (epilogueState target api c s) := by
  let start := leaveSite target
  have h0 : start < (words target).length := by cases target <;> decide +kernel
  have h1 : start+1 < (words target).length := by cases target <;> decide +kernel
  have h2 : start+2 < (words target).length := by cases target <;> decide +kernel
  have h3 : start+3 < (words target).length := by cases target <;> decide +kernel
  have h4 : start+4 < (words target).length := by cases target <;> decide +kernel
  let u := summary target api c s
  let u1 := popPair s u 3
  let u2 := popPair s u1 2
  let u3 := popPair s u2 1
  let u4 := popFinal s u3
  have st0 : Restoring target c.value s u := starting c entry
  have st1 : Restoring target c.value s u1 := pop_keeps st0 (by decide) (by decide)
  have st2 : Restoring target c.value s u2 := pop_keeps st1 (by decide) (by decide)
  have st3 : Restoring target c.value s u3 := pop_keeps st2 (by decide) (by decide)
  have p0 : u.pc = sitePC s.pc start := summarized_pc target api c s
  have p1 : u1.pc = sitePC s.pc (start+1) := by change u.pc + 4#64 = _; rw [p0,site_succ]
  have p2 : u2.pc = sitePC s.pc (start+2) := by change u1.pc + 4#64 = _; rw [p1,site_succ]
  have p3 : u3.pc = sitePC s.pc (start+3) := by change u2.pc + 4#64 = _; rw [p2,site_succ]
  have p4 : u4.pc = sitePC s.pc (start+4) := by change u3.pc + 4#64 = _; rw [p3,site_succ]
  have e0 := pop_step (c := c) entry st0 ⟨start,h0⟩ 3 (by decide) p0 (by cases target <;> rfl)
  have e1 := pop_step (c := c) entry st1 ⟨start+1,h1⟩ 2 (by decide) p1 (by cases target <;> rfl)
  have e2 := pop_step (c := c) entry st2 ⟨start+2,h2⟩ 1 (by decide) p2 (by cases target <;> rfl)
  have enc3 : (instructions target)[start+3]! = .ldp .W64 false (.gpr 29) .lr (.PostIndex .sp 64) := by
    cases target <;> rfl
  have pop : (program target s.pc).evalInst (instructions target)[start+3]! u3 = u4 := by
    rw [enc3]
    exact final_pair entry st3
  have frame3 : Frame s u3.mem target := by rw [st3.memory]; exact restore_frame target s c.value
  have e3 := main_step (c := c) entry ⟨start+3,h3⟩ p3 st3.running frame3 pop
  rw [enc3] at e3
  change Segment target s.pc api (continuation s) c u3 [⟨u3.pc, some (u3.sp,16), none, none⟩] u4 at e3
  rw [p3, st3.stackPointer] at e3
  have enc4 : (instructions target)[start+4]! = .ret .lr := by cases target <;> rfl
  have ret : (program target s.pc).evalInst (instructions target)[start+4]! u4 = returned s u3 := by rw [enc4]; rfl
  have e4 := main_step (c := c) entry ⟨start+4,h4⟩ p4 st3.running frame3 ret
  rw [enc4] at e4
  change Segment target s.pc api (continuation s) c u4 [⟨u4.pc, none, none, none⟩] (returned s u3) at e4
  rw [p4] at e4
  exact e0.append (e1.append (e2.append (e3.append e4)))

end Discv5.ShellNow.ARM64.System
