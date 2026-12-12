import Proofs.Discv5ShellCloseARM64WindowsPrologue
import Proofs.Discv5ShellCloseARM64WindowsBranch
import Proofs.Discv5ActionARM64Scalar

namespace Discv5.ShellClose.ARM64.Windows

open Arm64 Discv5.Baseline
open Discv5.ShellClose.Windows (Lifecycle)
open Discv5.ShellNow.ARM64.System (saved sitePC site_succ)
open Discv5.Copy.ARM64 (canRead_split)
open Discv5.ShellSockaddr.ARM64 (Within)
open Discv5.ENREndpoint.ARM64 (read64_same)

set_option maxRecDepth 7500
set_option maxHeartbeats 500000

private abbrev CloseContext := Discv5.ShellClose.Windows.Context

def held (s : State) : State :=
  ((saved s 4).writeReg64 (.gpr 19) (context s).base).setPC (sitePC s.pc 6)

def lifeLoaded (s : State) (life : Lifecycle) : State :=
  ((held s).writeReg64 (.gpr 9) life.encoding).setPC (sitePC s.pc 7)

def lifeCompared (s : State) (life : Lifecycle) : State :=
  ((lifeLoaded s life).setPState (AddWithCarry64 life.encoding (~~~1#64) true).2).setPC (sitePC s.pc 8)

def lifeSite (life : Lifecycle) : Nat :=
  if life == .socketUnknown || life == .startupUnknown then 27 else 9

def lifeSelected (s : State) (life : Lifecycle) : State :=
  (lifeCompared s life).setPC (sitePC s.pc (lifeSite life))

theorem originalContextWord {targets : ImportTargets} {c : CloseContext}
    {s : State} (entry : Entry targets c s) (offset : Nat) (fits : offset + 8 ≤ 64) :
    (saved s 4).mem.read64 ((context s).base + BitVec.ofNat 64 offset) =
      s.mem.read64 ((context s).base + BitVec.ofNat 64 offset) := by
  apply read64_same
  intro i bound
  have apart : ¬ Within (frame s).base (frame s).size
      ((context s).base + BitVec.ofNat 64 offset + BitVec.ofNat 64 i) := by
    intro written
    apply entry.frameContextApart _ (frameContains s (entry.valid _ (by simp)) written)
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]
    apply Discv5.Bucket.ARM64.offset_in (entry.valid (context s) (by simp))
    change offset + i < 64
    omega
  refine (savedFrameWrites s 4 (by decide)).1 _ ?_
  intro r member
  simp only [List.mem_singleton] at member
  subst r
  exact apart

private theorem savedContextReadable {targets : ImportTargets} {c : CloseContext}
    {s : State} (entry : Entry targets c s) (offset : Nat) (fits : offset + 8 ≤ 64) :
    (saved s 4).mem.canRead ((context s).base + BitVec.ofNat 64 offset) 8 = true := by
  have grant := entry.contextReadable
  change s.mem.canRead (context s).base 64 = true at grant
  rw [show 64 = offset + (8 + (64 - (offset + 8))) by omega, canRead_split, canRead_split] at grant
  exact (savedWrites s 4 (by decide)).2.2 _ _ (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp grant).2).1

def lifecycleTrace (s : State) (life : Lifecycle) : List Observation :=
  [observe (saved s 4) instructions[5]!, observe (held s) instructions[6]!,
   observe (lifeLoaded s life) instructions[7]!, observe (lifeCompared s life) instructions[8]!]

theorem selectLifecycle {targets : ImportTargets} {c : CloseContext}
    {replies : Replies} {s : State} (entry : Entry targets c s) :
    CertifiedReplay s targets replies (saved s 4) (lifecycleTrace s c.life) [] (lifeSelected s c.life) := by
  have writes := savedWrites s 4 (by decide)
  have first := executeMain (replies := replies) (u := saved s 4) entry writes ⟨5,by decide⟩
    rfl entry.live
    (show (program s.pc).evalInst instructions[5]! (saved s 4) = held s from by
      have effect : (program s.pc).evalInst instructions[5]! (saved s 4) =
          ((saved s 4).writeReg64 (.gpr 19) (context s).base).advancePC :=
        Discv5.Action.ARM64.move_gpr s.pc (saved s 4) (.gpr 19) .x0
      rw [effect]
      change ((saved s 4).writeReg64 (.gpr 19) (context s).base).setPC (sitePC s.pc 5 + 4#64) = _
      rw [site_succ]
      rfl)
  have second := executeMain (replies := replies) (u := held s) entry writes ⟨6,by decide⟩
    rfl entry.live
    (show (program s.pc).evalInst instructions[6]! (held s) = lifeLoaded s c.life from by
      have read : (held s).mem.canRead ((held s).readReg64 (.gpr 19) + 16) 8 = true :=
        savedContextReadable entry 16 (by decide)
      have effect : (program s.pc).evalInst instructions[6]! (held s) =
          ((held s).writeReg64 (.gpr 9) ((held s).mem.read64 ((held s).readReg64 (.gpr 19) + 16))).advancePC :=
        Discv5.Action.ARM64.load_gpr s.pc _ 9 19 16 read
      rw [effect]
      change ((held s).writeReg64 (.gpr 9) ((saved s 4).mem.read64 ((context s).base + 16))).advancePC = _
      have original : (saved s 4).mem.read64 ((context s).base + 16) =
          s.mem.read64 ((context s).base + 16) := originalContextWord entry 16 (by decide)
      rw [original, entry.contextValue.2]
      change ((held s).writeReg64 (.gpr 9) c.life.encoding).setPC (sitePC s.pc 6 + 4#64) = _
      rw [site_succ]
      rfl)
  have third := executeMain (replies := replies) (u := lifeLoaded s c.life) entry writes ⟨7,by decide⟩
    rfl entry.live
    (show (program s.pc).evalInst instructions[7]! (lifeLoaded s c.life) = lifeCompared s c.life from by
      change ((lifeLoaded s c.life).setPState (AddWithCarry64 c.life.encoding (~~~1#64) true).2).setPC
        (sitePC s.pc 7 + 4#64) = _
      rw [site_succ]
      rfl)
  have fourth := executeMain (replies := replies) (u := lifeCompared s c.life) entry writes ⟨8,by decide⟩
    rfl entry.live
    (show (program s.pc).evalInst instructions[8]! (lifeCompared s c.life) = lifeSelected s c.life from by
      change (if ConditionHolds .HI (AddWithCarry64 c.life.encoding (~~~1#64) true).2 then
        (lifeCompared s c.life).setPC (sitePC s.pc 8 + 76) else
        (lifeCompared s c.life).setPC (sitePC s.pc 8 + 4)) = _
      rw [lifecycleComparison]
      unfold lifeSelected lifeSite
      cases c.life <;> first | rfl | simp only [sitePC, BitVec.add_assoc] <;> rfl)
  exact first.append (second.append (third.append fourth))


def handleLoaded (s : State) (c : CloseContext) : State :=
  ((lifeSelected s c.life).writeReg64 .x0 c.slot).setPC (sitePC s.pc 10)

def handleCompared (s : State) (c : CloseContext) : State :=
  ((handleLoaded s c).setPState (AddWithCarry64 c.slot 1 false).2).setPC (sitePC s.pc 11)

def handleSite (c : CloseContext) : Nat := if c.slot = -1#64 then 16 else 12

def handleSelected (s : State) (c : CloseContext) : State :=
  (handleCompared s c).setPC (sitePC s.pc (handleSite c))

def handleTrace (s : State) (c : CloseContext) : List Observation :=
  [observe (lifeSelected s c.life) instructions[9]!, observe (handleLoaded s c) instructions[10]!,
   observe (handleCompared s c) instructions[11]!]

private theorem compareHandle (base : Address) (u : State) :
    (program base).evalInst instructions[10]! u =
      (u.setPState (AddWithCarry64 (u.readReg64 .x0) 1 false).2).advancePC := by
  rfl

theorem selectHandle {targets : ImportTargets} {c : CloseContext} {replies : Replies} {s : State}
    (entry : Entry targets c s) (active : lifeSite c.life = 9) :
    CertifiedReplay s targets replies (lifeSelected s c.life) (handleTrace s c) [] (handleSelected s c) := by
  let u := lifeSelected s c.life
  have writes := savedWrites s 4 (by decide)
  have pc : u.pc = sitePC s.pc 9 := congrArg (sitePC s.pc) active
  have first := executeMain (replies := replies) (u := u) entry writes ⟨9,by decide⟩
    pc entry.live
    (show (program s.pc).evalInst instructions[9]! u = handleLoaded s c from by
      have read : u.mem.canRead (u.readReg64 (.gpr 19) + 0) 8 = true :=
        savedContextReadable entry 0 (by decide)
      have effect : (program s.pc).evalInst instructions[9]! u =
          (u.writeReg64 .x0 (u.mem.read64 (u.readReg64 (.gpr 19) + 0))).advancePC :=
        Discv5.Action.ARM64.load_gpr s.pc _ 0 19 0 read
      rw [effect]
      have original : (saved s 4).mem.read64 ((context s).base + 0) = c.slot := by
        exact (originalContextWord entry 0 (by decide)).trans (by simpa only [BitVec.add_zero] using entry.contextValue.1)
      change (u.writeReg64 .x0 ((saved s 4).mem.read64 ((context s).base + 0))).setPC
        (u.pc + 4#64) = _
      rw [original, pc, site_succ]
      rfl)
  have second := executeMain (replies := replies) (u := handleLoaded s c) entry writes ⟨10,by decide⟩
    rfl entry.live
    (show (program s.pc).evalInst instructions[10]! (handleLoaded s c) = handleCompared s c from by
      have value : (handleLoaded s c).readReg64 .x0 = c.slot := rfl
      rw [compareHandle, value]
      change ((handleLoaded s c).setPState (AddWithCarry64 c.slot 1 false).2).setPC
        (sitePC s.pc 10 + 4#64) = _
      rw [site_succ]
      rfl)
  have third := executeMain (replies := replies) (u := handleCompared s c) entry writes ⟨11,by decide⟩
    rfl entry.live
    (show (program s.pc).evalInst instructions[11]! (handleCompared s c) = handleSelected s c from by
      change (if (AddWithCarry64 c.slot 1 false).2.z then
        (handleCompared s c).setPC (sitePC s.pc 11 + 20)
      else (handleCompared s c).setPC (sitePC s.pc 11 + 4)) = _
      rw [socketSentinelCompare]
      unfold handleSelected handleSite
      by_cases absent : c.slot = -1#64
      · simp only [absent, beq_self_eq_true, if_true, sitePC, BitVec.add_assoc]
        rfl
      · simp only [absent, beq_eq_false_iff_ne.mpr absent, Bool.false_eq_true, if_false]
        exact congrArg (handleCompared s c).setPC (site_succ s.pc 11))
  exact first.append (second.append third)

end Discv5.ShellClose.ARM64.Windows
