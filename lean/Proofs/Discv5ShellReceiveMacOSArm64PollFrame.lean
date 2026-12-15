import Proofs.Discv5ShellReceiveMacOSArm64PollPrefix

namespace Discv5.ShellReceive.MacOS.ARM64

open Arm64 Discv5.Baseline
open Discv5.ShellNow.ARM64.System (Loaded sitePC)
open Discv5.ShellSockaddr.ARM64 (Within observe Observation)
open Discv5.ShellReceive.MacOS.X86_64 (ProcessView NativeReceive)

set_option maxRecDepth 5000
set_option maxHeartbeats 2400000

open Discv5.ShellReceive.MacOSWait (WaitPlan)

def SavedFrame (s t : State) :=
  t.sp = s.sp ∧ ∀ n : Nat, n + 8 ≤ 64 → t.mem.read64 (s.sp + BitVec.ofNat 64 n) =
    s.mem.read64 (s.sp + BitVec.ofNat 64 n)

theorem SavedFrame.reload {s t out : State} (h : SavedFrame s t)
    (ok : Reloaded t out) : Reloaded s out := by
  obtain ⟨stack,values⟩ := h
  obtain ⟨live,sp,status,x19,x20,x21,x22,x23,x24,fp,lr,pc⟩ := ok
  rw [stack] at sp x19 x20 x21 x22 x23 x24 fp lr pc
  have zero := values 0 (by decide)
  rw [show BitVec.ofNat 64 0 = 0#64 by rfl, BitVec.add_zero] at zero
  exact ⟨live,sp,status,x19.trans (values 16 (by decide)),x20.trans (values 24 (by decide)),
    x21.trans (values 32 (by decide)),x22.trans (values 40 (by decide)),x23.trans (values 48 (by decide)),
    x24.trans (values 56 (by decide)),fp.trans zero,lr.trans (values 8 (by decide)),
    pc.trans (values 8 (by decide))⟩

theorem stack_separation (sp : Address) {j off n : Nat} (small : j < 64)
    (above : 64 ≤ off) (last : off + n ≤ 272) :
    Apart (sp + BitVec.ofNat 64 j) (sp + BitVec.ofNat 64 off) n := by
  intro k hk same
  rw [BitVec.add_assoc, ← BitVec.ofNat_add] at same
  have rel : BitVec.ofNat 64 (off+k) = BitVec.ofNat 64 j := by
    simpa only [BitVec.add_right_inj] using same
  have equal := congrArg BitVec.toNat rel
  rw [BitVec.toNat_ofNat, BitVec.toNat_ofNat] at equal
  omega

theorem half_outside {p a : Address} (m : Memory) (v : BitVec 16) (free : Apart p a 2) :
    (m.write16 a v).cells p = m.cells p := by
  simp only [Memory.write16,Memory.write8,if_neg (Ne.symm (free 0 (by decide))),
    if_neg (Ne.symm (free 1 (by decide)))]

theorem poll_spills {s api t : State} {process : ProcessView} {mode : WaitPlan}
    {poll : SocketPoll mode} {reply : ServiceReturn}
    (saved : ∀ j < 64, Apart (s.sp + BitVec.ofNat 64 j) process.errnoAddress 4)
    (sp : api.sp = s.sp)
    (prepared : api.mem = (s.mem.write32 (s.sp + 200) ((pollSocket s).truncate 32)).write32
      (s.sp + 204) 1)
    (result : PollReply poll process api reply)
    (stack : t.sp = s.sp) (finalMem : t.mem = reply.memory) : SavedFrame s t := by
  refine ⟨stack, ?_⟩
  obtain ⟨flags, errno, memory⟩ := result.writes
  intro n within
  apply same_word
  intro i fit
  have small : n + i < 64 := by omega
  rw [BitVec.add_assoc, ← BitVec.ofNat_add, finalMem,memory,sp,prepared,
    word_outside _ _ (saved (n+i) small)]
  have field := stack_separation s.sp (off := 206) (n := 2) small (by decide) (by decide)
  refine (half_outside _ _ field).trans ?_
  refine (word_outside _ _ (stack_separation s.sp (off := 204) small (by decide) (by decide))).trans ?_
  exact word_outside _ _ (stack_separation s.sp (off := 200) small (by decide) (by decide))

end Discv5.ShellReceive.MacOS.ARM64
