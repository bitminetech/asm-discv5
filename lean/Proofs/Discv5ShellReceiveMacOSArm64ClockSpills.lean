import Proofs.Discv5ShellReceiveMacOSArm64SavedWords
import Proofs.Discv5ShellReceiveMacOSArm64DecisionFrame

namespace Discv5.ShellReceive.MacOS.ARM64

open Arm64 Discv5.Baseline
open Discv5.ShellNow.ARM64.System (Loaded sitePC)
open Discv5.ShellSockaddr.ARM64 (Within observe Observation)


set_option maxRecDepth 5000
set_option maxHeartbeats 2400000

namespace Now

theorem held_over_clock {s t : State} (sp : t.sp = savedBase s)
    (external : Discv5.ShellNow.ARM64.System.OutsideFrame (childState s) t .macos) :
    SavedFrame (childState s) t := by
  refine ⟨sp, ?_⟩
  intro n within
  apply same_word
  intro i small
  apply external
  rintro ⟨k,hk,eq⟩
  let a := (childState s).sp
  change a + BitVec.ofNat 64 n + BitVec.ofNat 64 i = a - 64#64 + BitVec.ofNat 64 k at eq
  have raised := congrArg (fun x : Address => x + 64#64) eq
  change a + BitVec.ofNat 64 n + BitVec.ofNat 64 i + BitVec.ofNat 64 64 =
    a - 64#64 + BitVec.ofNat 64 k + 64#64 at raised
  have move : a - 64#64 + BitVec.ofNat 64 k + 64#64 = a + BitVec.ofNat 64 k := by
    rw [BitVec.add_assoc,BitVec.add_comm (BitVec.ofNat 64 k),← BitVec.add_assoc, BitVec.sub_add_cancel]
  rw [move, BitVec.add_assoc, BitVec.add_assoc, ← BitVec.ofNat_add, ← BitVec.ofNat_add] at raised
  have same := congrArg BitVec.toNat ((BitVec.add_right_inj a).mp raised)
  rw [BitVec.toNat_ofNat,BitVec.toNat_ofNat] at same
  omega

structure ReturnedFrame (s out : State) : Prop where
  live : out.status = .Running
  stack : out.sp = s.sp
  status : out.readReg64 .x0 = 0
  x19 : out.readReg64 (.gpr 19) = s.readReg64 (.gpr 19)
  x20 : out.readReg64 (.gpr 20) = s.readReg64 (.gpr 20)
  x21 : out.readReg64 (.gpr 21) = s.readReg64 (.gpr 21)
  x22 : out.readReg64 (.gpr 22) = s.readReg64 (.gpr 22)
  x23 : out.readReg64 (.gpr 23) = s.readReg64 (.gpr 23)
  x24 : out.readReg64 (.gpr 24) = s.readReg64 (.gpr 24)
  fp : out.readReg64 (.gpr 29) = s.readReg64 (.gpr 29)
  link : out.readReg64 .lr = s.readReg64 .lr
  pc : out.pc = s.readReg64 .lr

theorem restored_entry {s t out : State}
    (saved : SavedFrame (childState s) t) (reload : Reloaded t out) :
    ReturnedFrame s out := by
  have r := saved.reload reload
  obtain ⟨fp, link⟩ := saved_words s 0 (by decide)
  obtain ⟨x19,x20⟩ := saved_words s 1 (by decide)
  obtain ⟨x21,x22⟩ := saved_words s 2 (by decide)
  obtain ⟨x23,x24⟩ := saved_words s 3 (by decide)
  change (childState s).mem.read64 (savedBase s + 0#64) = _ at fp
  rw [BitVec.add_zero] at fp
  refine ⟨r.live,r.stack.trans ?_,r.status,r.x19.trans x19,r.x20.trans x20,r.x21.trans x21,
    r.x22.trans x22,r.x23.trans x23,r.x24.trans x24,r.fp.trans fp,r.link.trans link,
    r.pc.trans link⟩
  exact BitVec.sub_add_cancel s.sp 272#64

end Now

end Discv5.ShellReceive.MacOS.ARM64
