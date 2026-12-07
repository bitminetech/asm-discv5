import Proofs.Discv5NodeFindX86_64Prepare
import Proofs.Discv5NodeFindX86_64Call

namespace Discv5.NodeFind.X86_64

open X86 Discv5.Baseline
open Discv5.Bucket.X86_64 (spillAddress)

set_option Elab.async false
set_option maxRecDepth 4096
set_option maxHeartbeats 1000000

def callEvent (s : Cpu) : Access :=
  ⟨sitePC s.rip 17, 5, none, some (spillAddress s 8, 8)⟩

def probeTrace (s : Cpu) (index : Nat) : List Access :=
  let p := slotAddress (table s) index
  [readEvent s.rip 12 (p + 104#64) 1, event s.rip 13] ++
    if (slotData s index).marker != 0#8 then
      [event s.rip 14, event s.rip 15, event s.rip 16, callEvent s] ++
        compareEvents s.rip (p + 0#64) (needle s) (spillAddress s 8) ++
        [event s.rip 18, event s.rip 19]
    else []

private theorem equal_or_zero (a b : Nat → BitVec 8) :
    (Discv5.Reference.byteEqual a b 32 == 0#64) = !(Discv5.Reference.byteEqual a b 32 == 1#64) := by
  unfold Discv5.Reference.byteEqual
  split <;> rfl

theorem probe {a : Authority} {initial first : Cpu} (callee : CheckedCompare) (entry : Entry a initial)
    {index count : Nat} (listed : index < slotCount) (ready : LoopState initial first 12 index count) :
    ∃ t, Replay initial.rip (continuation initial) first
      (probeTrace initial index ++
        if qualifies (request initial) (slotData initial index)
          then [event initial.rip 20, event initial.rip 21] else []) t ∧
      (if qualifies (request initial) (slotData initial index) then
        Cursor initial 26 t ∧ t.regs.rax = slotAddress (table initial) index ∧
          t.regs.rsp = spillAddress initial 7
       else LoopState initial t 22 index count) := by
  let p := slotAddress (table initial) index
  let marker := (slotData initial index).marker
  obtain ⟨h12, c13, zf⟩ := ready.cursor.cmpAt (j := 13) entry .r12 104 6 rfl rfl
  have address : first.regs.get .r12 + 104#64 = p + 104#64 := by
    change first.regs.r12 + 104#64 = _
    rw [ready.slot]
  have h12' : Replay initial.rip (continuation initial) first [readEvent initial.rip 12 (p + 104#64) 1]
      (cmpByte first (first.regs.r12 + 104#64) (sitePC initial.rip 13)) := by
    change Replay initial.rip (continuation initial) first [readEvent initial.rip 12 (first.regs.get .r12 + 104#64) 1]
      _ at h12
    exact congrArg (fun q => Replay initial.rip (continuation initial) first
      [readEvent initial.rip 12 q 1] (cmpByte first (first.regs.r12 + 104#64) (sitePC initial.rip 13))) address ▸ h12
  change (cmpByte first (first.regs.r12 + 104#64) (sitePC initial.rip 13)).flags.zf =
    (first.mem.read (first.regs.get .r12 + 104#64) == 0#8) at zf
  have markerValue : first.mem.read (first.regs.get .r12 + 104#64) = marker := by
    rw [address]
    exact ready.cursor.frame.outside.marker entry listed
  rw [markerValue] at zf
  by_cases free : marker = 0#8
  · have test : Cc.e.eval (cmpByte first (first.regs.r12 + 104#64) (sitePC initial.rip 13)).flags = true := by
      change (cmpByte first (first.regs.r12 + 104#64) (sitePC initial.rip 13)).flags.zf = true
      rw [zf, free]
      rfl
    obtain ⟨h13, c22⟩ := c13.branchAt (j := 22) entry .e 26 true rfl test rfl
    have inactive : ((slotData initial index).marker != 0#8) = false := by
      change (marker != 0#8) = false
      rw [free]
      rfl
    have reject : qualifies (request initial) (slotData initial index) = false := by
      change (((slotData initial index).marker != 0#8) && _) = false
      rw [inactive]
      rfl
    refine ⟨(cmpByte first (first.regs.r12 + 104#64) (sitePC initial.rip 13)).setRip (sitePC initial.rip 22), ?_, ?_⟩
    · simpa only [probeTrace, inactive, Bool.false_eq_true, if_false, List.append_nil, reject] using h12'.append h13
    · rw [reject]
      exact ⟨c22, ready.needle, ready.slot, ready.count, ready.stack⟩
  · have test : Cc.e.eval (cmpByte first (first.regs.r12 + 104#64) (sitePC initial.rip 13)).flags = false := by
      change (cmpByte first (first.regs.r12 + 104#64) (sitePC initial.rip 13)).flags.zf = false
      rw [zf]
      exact beq_eq_false_iff_ne.mpr free
    obtain ⟨h13, c14⟩ := c13.branchAt (j := 14) entry .e 26 false rfl test rfl
    obtain ⟨h14, c15⟩ := c14.moveAt (j := 15) entry .rdi .r12 3 rfl rfl
    obtain ⟨h15, c16⟩ := c15.moveAt (j := 16) entry .rsi .rbx 3 rfl rfl
    obtain ⟨h16, c17⟩ := c16.immAt (j := 17) entry .rdx 32 5 rfl rfl
    have active : ((slotData initial index).marker != 0#8) = true := by
      change (marker != 0#8) = true
      simp [free]
    obtain ⟨u, called, c18, sp, result, keepNeedle, keepSlot, keepCount⟩ :=
      invoke_compare callee entry c17 index listed ready.stack
        (by change first.regs.r12 = p + 0#64; rw [BitVec.add_zero]; exact ready.slot) ready.needle rfl
    have identifier : u.regs.rbx = needle initial := keepNeedle.trans ready.needle
    have slot : u.regs.r12 = p := keepSlot.trans ready.slot
    have remains : u.regs.r13 = BitVec.ofNat 64 count := keepCount.trans ready.count
    obtain ⟨h18, c19, observed⟩ := c18.testAt (j := 19) entry rfl rfl
    have probeResult : Cc.e.eval (testRax u (sitePC initial.rip 19)).flags =
        !(qualifies (request initial) (slotData initial index)) := by
      change (testRax u (sitePC initial.rip 19)).flags.zf = _
      rw [observed, result, equal_or_zero]
      change (!_ : Bool) = !(((slotData initial index).marker != 0#8) && _)
      rw [active]
      rfl
    have prefixRun := h12'.append (h13.append (h14.append (h15.append (h16.append (called.append h18)))))
    cases q : qualifies (request initial) (slotData initial index)
    · obtain ⟨h19, c22⟩ := c19.branchAt (j := 22) entry .e 5 true rfl
        (probeResult.trans (congrArg Bool.not q)) rfl
      refine ⟨(testRax u (sitePC initial.rip 19)).setRip (sitePC initial.rip 22), ?_, ?_⟩
      · simpa only [probeTrace, active, q, Bool.true_eq, Bool.false_eq_true, if_true, if_false,
          List.append_nil, List.append_assoc, List.singleton_append, List.cons_append, List.nil_append,
          callEvent] using prefixRun.append h19
      · exact ⟨c22, identifier, slot, remains, sp⟩
    · obtain ⟨h19, c20⟩ := c19.branchAt (j := 20) entry .e 5 false rfl
        (probeResult.trans (congrArg Bool.not q)) rfl
      obtain ⟨h20, c21⟩ := c20.moveAt (j := 21) entry .rax .r12 3 rfl rfl
      obtain ⟨h21, c26⟩ := c21.jumpAt (j := 26) entry 14 rfl rfl
      let chosen := (testRax u (sitePC initial.rip 19)).setRip (sitePC initial.rip 20)
      let t := (movePC chosen .rax chosen.regs.r12 (sitePC initial.rip 21)).setRip (sitePC initial.rip 26)
      refine ⟨t, ?_, ?_⟩
      · simpa only [probeTrace, active, q, Bool.true_eq, if_true, List.append_assoc,
          List.singleton_append, List.cons_append, List.nil_append, callEvent] using
          prefixRun.append (h19.append (h20.append h21))
      · exact ⟨c26, slot, sp⟩

end Discv5.NodeFind.X86_64
