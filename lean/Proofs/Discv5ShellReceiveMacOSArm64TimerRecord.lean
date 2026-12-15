import Proofs.Discv5ShellReceiveMacOSArm64TimerField

namespace Discv5.ShellReceive.MacOS.ARM64

open Arm64 Discv5.Baseline
open Discv5.ShellNow.ARM64.System (Loaded sitePC)
open Discv5.ShellSockaddr.ARM64 (Within observe Observation)
open Discv5.ShellReceive.MacOS.X86_64 (ProcessView NativeReceive)

set_option maxRecDepth 5000
set_option maxHeartbeats 2400000

open Discv5.ShellReceive.MacOSQueue (CancelState)

namespace Timer

variable {c : Context} {s t u : State}

open Discv5.ShellReceive.MacOSQueue (Queue)
open Discv5.Bucket.ARM64 (read64_write64 read64_write64_disjoint write64_outside)

open Discv5.Bucket.ARM64 (savePair)

theorem pair {slot : Nat} (a : Area c) (x : WritePoint c s slot)
    (off : Nat) (l r : Reg) (fit : off+16 ≤ 272) (room : slot < Linked.words.length)
    (enc : decode (Linked.words[slot]'room) =
      some (.stp .W64 l r (.Offset .sp (BitVec.ofNat 64 off)))) :
    let t := (savePair s (atOffset s.sp off) l r).advancePC
    ∃ trace, trace.length = 1 ∧ Segment c.base c.stop s trace t ∧ WritePoint c t (slot+1) := by
  have first := x.grant off 8 (by omega)
  have second : s.mem.canWrite (atOffset s.sp off + 8) 8 = true := by
    unfold atOffset
    rw [BitVec.add_assoc]
    have value := x.grant (off+8) 8 (by omega)
    unfold atOffset at value
    rw [BitVec.ofNat_add] at value; exact value
  have step := x.active.step x.pc _ room enc
  have effect : (linkedProgram c.base).evalInst (.stp .W64 l r (.Offset .sp (BitVec.ofNat 64 off))) s =
      (savePair s (atOffset s.sp off) l r).advancePC :=
    storePair c.base s _ l r x.active.aligned first second
  rw [effect] at step
  have space : WritableSpan c.base (atOffset s.sp off) 16 := by
    rw [x.active.stack]; exact a.frame.subspan off 16 fit
  have mem : Access c s.mem := ⟨x.active.loans,x.write⟩
  have grant := mem.storePair (s.readReg64 l) (s.readReg64 r) space
  exact ⟨_,rfl,step,x.active.replace rfl ⟨rfl,rfl,rfl⟩ x.active.live grant.loans,
    advance x.pc,grant.frame⟩

theorem write_record (a : Area c) (x : WritePoint c s 60) :
    let t := timerPairs (timerFFlags s)
    ∃ trace, trace.length = 10 ∧ Segment c.base c.stop s trace t ∧ WritePoint c t 70 ∧
      t.mem = timerRecord s.mem c.sp (s.readReg64 (.gpr 24)) ∧ Kept s t ∧
      t.readReg64 (.gpr 24) = s.readReg64 (.gpr 24) := by
  obtain ⟨a₁,n₁,p₁,x₁⟩ := field a x .X64 64 1 .W64 .MOVZ 1 rfl (.inl rfl)
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
  obtain ⟨a₂,n₂,p₂,x₂⟩ := field a x₁ .H16 72 0x00000000fffffff9 .W32 .MOVN 6 rfl (.inr rfl)
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
  obtain ⟨a₃,n₃,p₃,x₃⟩ := field a x₂ .H16 74 81 .W32 .MOVZ 81 rfl (.inl rfl)
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
  obtain ⟨a₄,n₄,p₄,x₄⟩ := field a x₃ .W32 76 392 .W32 .MOVZ 392 rfl (.inl rfl)
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
  obtain ⟨a₅,n₅,p₅,x₅⟩ := pair a x₄ 80 (.gpr 24) .xzr (by decide) (by decide) (by decide +kernel)
  obtain ⟨a₆,n₆,p₆,x₆⟩ := pair a x₅ 96 .xzr .xzr (by decide) (by decide) (by decide +kernel)
  refine ⟨_,?_,((((p₁.append p₂).append p₃).append p₄).append p₅).append p₆,
    x₆,?_,⟨rfl,rfl,rfl⟩,rfl⟩
  · simp [n₁,n₂,n₃,n₄,n₅,n₆]
  · rw [← x.active.stack]; exact timer_memory s

end Timer

end Discv5.ShellReceive.MacOS.ARM64
