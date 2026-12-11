import Proofs.Discv5ShellReceiveARM64LinuxPadRun
import Proofs.Discv5ShellReceiveARM64LinuxEndpointCall

namespace Discv5.ShellReceive.ARM64.Linux

open Arm64 Discv5.Baseline

private theorem endpoint_readable (profile : Discv5.ShellEndpoint.ARM64.Profile)
    (s : State) (a : Address) (n : Nat) (read : s.mem.canRead a n = true) :
    (Discv5.ShellEndpoint.ARM64.nativeState profile s).mem.canRead a n = true := by
  open Discv5.ShellEndpoint.ARM64 in
  unfold nativeState
  by_cases v4 : is4 profile s
  · rw [if_pos v4]
    change ((mem4 (portStored s).mem (output s) _).canRead a n) = true
    unfold mem4
    apply word_readable
    rw [Discv5.ENREndpoint.ARM64.write32_bytes]
    apply bytes_readable
    exact word_readable _ _ _ _ _ (word_readable _ _ _ _ _
      (word_readable _ _ _ _ _ (word_readable _ _ _ _ _ (word_readable _ _ _ _ _ read))))
  · rw [if_neg v4]
    by_cases v6 : is6 profile s
    · rw [if_pos v6]
      split
      · change ((mem4 (portStored s).mem (output s) _).canRead a n) = true
        unfold mem4
        apply word_readable
        rw [Discv5.ENREndpoint.ARM64.write32_bytes]
        apply bytes_readable
        exact word_readable _ _ _ _ _ (word_readable _ _ _ _ _
          (word_readable _ _ _ _ _ (word_readable _ _ _ _ _ (word_readable _ _ _ _ _ read))))
      · have same : (ready6 profile s).mem = (portStored s).mem := by
          unfold ready6
          split <;> rfl
        change ((mem6 (ready6 profile s).mem (output s) _ _).canRead a n) = true
        rw [same]
        unfold mem6
        repeat apply word_readable
        exact read
    · rw [if_neg v6]
      change (portStored s).mem.canRead a n = true
      exact word_readable _ _ _ _ _ (word_readable _ _ _ _ _
        (word_readable _ _ _ _ _ (word_readable _ _ _ _ _ (word_readable _ _ _ _ _ read))))

theorem endpoint_caller_frame {table socket deadline s t u path}
    (e : Entry table socket deadline s) (stable : Frame s t)
    (running : t.status = .Running) (stack : t.sp = localBase s)
    (eventAddr : t.readReg64 (.gpr 21) = (eventStorage s).base)
    (child : Discv5.ShellEndpoint.ARM64.Completed .linux (endpointBase s.pc) (endpointLink s.pc)
      (atEndpoint s t) path u) :
    Frame s u ∧ (Saved s t → Saved s u) := by
  let start := atEndpoint s t
  have fromAddr : start.readReg64 .x0 = localBase s + (64 : Address) := by
    change t.sp + 64#64 = _
    rw [stack]
    rfl
  have toAddr : start.readReg64 .x1 = (eventStorage s).base + (16 : Address) := by
    change t.readReg64 (.gpr 21) + 16#64 = _
    rw [eventAddr]
    rfl
  have valid := endpoint_entry e (t := start) stable running rfl stack rfl fromAddr toAddr
  have registered := (ARM64.Linux.discv5_shell_endpoint.equal.memorySafety _ _ _ valid child).2
  have model := (Discv5.ShellEndpoint.ARM64.run valid).1
  have same := (Discv5.ShellEndpoint.ARM64.Completed.unique child model).1
  have outside (a : Address) (away : ¬ (eventStorage s).Contains a) :
      u.mem.cells a = t.mem.cells a := by
    apply registered.1
    rintro ⟨i, fit, loc⟩
    apply away
    rw [loc]
    change (eventStorage s).Contains (start.readReg64 .x1 + BitVec.ofNat 64 i)
    rw [toAddr]
    exact offset_span (e.regions (eventStorage s) (by simp [writableRegions]))
      (off := 16) (width := 32) (by change 48 ≤ 1336; decide) i fit
  refine ⟨stable.trans (fun a away => outside a ?_) registered.2 ?_, fun saved => saved_event e saved outside⟩
  · exact fun inEvent => away ⟨eventStorage s, by simp [writableRegions], inEvent⟩
  · intro a n read
    rw [same]
    exact endpoint_readable .linux start a n read

end Discv5.ShellReceive.ARM64.Linux
