import Proofs.Discv5ShellOpenARM64WindowsEndpoint

namespace Discv5.ShellOpen.ARM64.Windows

open Arm64 Discv5.Baseline
open Discv5.ShellOpen.Windows
open Discv5.ShellSockaddr (UDPEndpoint)

variable {ep : UDPEndpoint} {s t u z : State} {v : Surface} {c : Environment}
  {i : Slot} {n : Nat} {effects : List Receipt}

open Discv5.ShellEndpoint (Sockaddr)
open Discv5.ShellEndpoint.ARM64 (fields readEndpoint)
open Discv5.ShellSockaddr.ARM64 (Within)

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

theorem endpointWorking (e : Entry ep s) (w : Working s u v) (args : EndpointInput s u)
    {trace} (child : Discv5.ShellEndpoint.ARM64.Completed .windows u.pc (continuation u) u trace z)
    (bytes : NameBytes s c) (memory : NameMemory s u c) {addr : Sockaddr}
    (valid : LocalAddress ep addr) (reply : c.replies.name = .ok addr) :
    Working s z (withEndpoint v (Discv5.ShellEndpoint.reference addr).2) ∧
    z.pc = pcAt s.pc 88 ∧ z.readReg64 (.gpr 22) = u.readReg64 (.gpr 22) := by
  have checked := endpoint_entry e w.frame w.running args.pc w.stack args.link args.source args.dest
  have proof := ARM64.Windows.discv5_shell_endpoint.equal
  obtain ⟨live, exit, stack, keep⟩ := proof.abi _ _ _ checked child
  obtain ⟨_, outside, perms⟩ := proof.memorySafety _ _ _ checked child
  have name := (proof.reference _ _ _ checked child).2
  have decoded := endpointName args bytes memory valid reply
  change readEndpoint z.mem (u.readReg64 .x1) = (Discv5.ShellEndpoint.reference (fields .windows u)).2 at name
  rw [args.dest, decoded] at name
  change ∀ a, ¬ Within (u.readReg64 .x1) 32 a → z.mem.cells a = u.mem.cells a at outside
  rw [args.dest] at outside
  have untouched (a : Address) (away : ¬ (eventStorage s).Contains a) :
      z.mem.cells a = u.mem.cells a :=
    outside a (fun hit => away (data_inside e hit))
  have model := (Discv5.ShellEndpoint.ARM64.run checked).1
  have same := (Discv5.ShellEndpoint.ARM64.Completed.unique child model).1
  have stable : Frame s z := by
    refine w.frame.trans (fun a away => untouched a ?_) perms ?_
    · exact fun inEvent => away ⟨_, by simp [writableRegions], inEvent⟩
    · intro a width read
      rw [same]
      exact endpoint_readable .windows u a width read
  refine ⟨⟨stable, saved_event e w.saved untouched, live, stack.trans w.stack, ?_, ?_, ?_,
    surfaceAfter e w _ name outside, ?_⟩, exit.trans args.link, ?_⟩
  · exact (keep 19 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans
      w.inputAddr
  · exact (keep 20 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans
      w.contextAddr
  · exact (keep 21 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans
      w.eventAddr
  · intro j lo hi
    exact (untouched _ (e.outputsApart _ (Discv5.Bucket.ARM64.offset_in
      (e.regions (context s) (by simp [writableRegions])) hi))).trans (w.tail j lo hi)
  · exact keep 22 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)

theorem endpointAdapter (e : Entry ep s) (w : Working s u v) (args : EndpointInput s u)
    (bytes : NameBytes s c) (memory : NameMemory s u c) {addr : Sockaddr}
    (valid : LocalAddress ep addr) (reply : c.replies.name = .ok addr) :
    ∃ z, Path s c u z (withEndpoint v (Discv5.ShellEndpoint.reference addr).2) 88 26 ∧
      z.readReg64 (.gpr 22) = u.readReg64 (.gpr 22) := by
  have entry := endpoint_entry e w.frame w.running args.pc w.stack args.link args.source args.dest
  obtain ⟨z, trace, run, len, _⟩ := ARM64.Windows.discv5_shell_endpoint.equal.termination _ entry
  obtain ⟨after, pos, keep⟩ := endpointWorking e w args run bytes memory valid reply
  have live : u.pc ≠ continuation s := by
    rw [args.pc]
    exact childLive e (endpointCode s) (by simp [executableRegions])
  have read : ReadLoan s u (u.readReg64 .x0) 24 := by
    rw [args.source]
    simpa only [BitVec.add_zero] using local_read_loan e w.frame (off := 0) (width := 24) (by decide)
  have write : WriteLoan s u (u.readReg64 .x1) 32 := by
    rw [args.dest]
    exact write_loan e w.frame (r := eventStorage s) (by simp [writableRegions])
      (off := 24) (of_decide_eq_true rfl)
  have shape : NameShape (layout s) c.replies u := by
    obtain ⟨m, mem⟩ := memory
    obtain ⟨tag, _, _, _, six⟩ := bytes addr reply m
    rw [← mem] at tag six
    refine ⟨args.source, args.dest, addr, reply, ?_, ?_⟩
    · have fam : addr.family = 2#16 ∨ addr.family = 10#16 := by
        rw [valid.1]
        split <;> simp
      unfold Discv5.ShellEndpoint.ARM64.familyTag Discv5.ShellEndpoint.ARM64.family
        Discv5.ShellEndpoint.ARM64.input
      rw [args.source]
      rcases fam with f | f <;> simp [tag, f, Discv5.ShellEndpoint.ARM64.inet6]
    · intro f
      rw [args.source]
      exact ⟨(six f).1, (six f).2.1⟩
  have exec := Directed.endpoint (old := none) (c := c) args.pc live args.link w.stack entry read write shape run (.done _)
  exact ⟨z, ⟨after, pos, _, exec, by simp [len]⟩, keep⟩

end Discv5.ShellOpen.ARM64.Windows
