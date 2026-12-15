import Proofs.Discv5ShellReceiveMacOSArm64ClockMap

namespace Discv5.ShellReceive.MacOS.ARM64

open Arm64 Discv5.Baseline
open Discv5.ShellNow.ARM64.System (Loaded sitePC)
open Discv5.ShellSockaddr.ARM64 (Within observe Observation)


set_option maxRecDepth 5000
set_option maxHeartbeats 2400000

namespace Now
open Discv5.ShellNow.ARM64.System

def codeArea (s : State) : Region := ⟨start s, (image .macos).length⟩
def stubArea (s : State) : Region := ⟨stub s, 12⟩
def gotArea (s : State) : Region := ⟨got s, 8⟩

structure ClockLayout (s : State) (api : Address) : Prop where
  initial : ClockMap s api s.mem
  separate : ClockSeparate s
  lower : 336 ≤ s.sp.toNat
  aligned : s.sp.toNat % 16 = 0
  code : (codeArea s).Valid
  imported : (stubArea s).Valid
  slot : (gotArea s).Valid
  native : api.toNat % 4 = 0 ∧ ¬ (codeArea s).Contains api ∧ ¬ (stubArea s).Contains api
  loan : ∀ a, Within (stackBase s) 64 a →
    ¬ (codeArea s).Contains a ∧ ¬ (stubArea s).Contains a ∧ ¬ (gotArea s).Contains a
  outside : ¬ (codeArea s).Contains (sitePC s.pc 9) ∧
    ¬ (stubArea s).Contains (sitePC s.pc 9) ∧ sitePC s.pc 9 ≠ api

theorem clock_grant {s : State} {api : Address} (h : ClockLayout s api)
    (live : s.status = .Running) (loaded : Loaded Linked.words s.pc s.mem)
    (space : SaveSpace s.pc s) : Entry .macos api (childState s) := by
  have map := clock_map_preserved h.initial h.separate
  have pc : (entryState s).pc = sitePC s.pc 8 := by
    change s.pc + 4#64 + 4#64 + 4#64 + 4#64 + 4#64 + 4#64 + 4#64 + 4#64 = _
    simp [sitePC, BitVec.add_assoc, BitVec.reduceAdd]
  have target : (childState s).pc = start s := by
    change (entryState s).pc + LocalCall.now.displacement = _
    rw [pc]
    exact local_call_target .now s.pc
  have link : continuation (childState s) = sitePC s.pc 9 := by
    change (entryState s).pc + 4#64 = _
    rw [pc]
    simp [sitePC, BitVec.add_assoc, BitVec.reduceAdd]
  have caller : Loaded Linked.words s.pc (childState s).mem :=
    save_images loaded space ⟨8,by decide⟩
  have resumeAt := caller ⟨9,by rw [Linked.length]; decide⟩
  have current : (childState s).sp.toNat = s.sp.toNat - 272 := by
    change (s.sp - 272#64).toNat = _
    rw [BitVec.toNat_sub]
    change (2^64 - 272 + s.sp.toNat) % 2^64 = _
    have := h.lower
    have := s.sp.isLt
    omega
  have main : mainRegion .macos (childState s) = codeArea s := by
    unfold mainRegion; rw [target]; rfl
  have imp : importRegion .macos (childState s) = stubArea s := by
    unfold importRegion; rw [target]; rfl
  have pointer : slotRegion .macos (childState s) = gotArea s := by
    unfold slotRegion; rw [target]; rfl
  refine ⟨?_,?_,live,?_,?_,?_,?_,?_,map.executable,h.native.1,?_,?_,?_,map.read,map.write,
    ?_,?_,?_,?_⟩
  · rw [target]; exact map.code
  · rw [target]; exact map.helper
  · rw [main]; exact h.code
  · rw [imp]; exact h.imported
  · rw [pointer]; exact h.slot
  · rw [target]; exact map.slotRead
  · rw [target]; exact map.eager
  · rw [main,imp]; exact h.native.2
  · change 64 ≤ _
    have := h.lower
    omega
  · have := h.lower
    have := h.aligned
    omega
  · rw [main,imp,pointer]; exact h.loan
  · rw [link]; exact resumeAt.2.1
  · rw [link]; exact resumeAt.1
  · rw [main,imp,link]; exact h.outside

end Now

end Discv5.ShellReceive.MacOS.ARM64
