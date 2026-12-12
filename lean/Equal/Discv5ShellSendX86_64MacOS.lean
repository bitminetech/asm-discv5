import Requirements.Discv5ShellSendX86_64MacOS

namespace Discv5.ShellSend.X86_64.MacOS

open X86 Discv5.Baseline
open Discv5.ShellSend.X86_64.Linux (patch patch_readN)

set_option maxRecDepth 6500

private theorem returnPeer : ReturningConcurrency := by
  intro api g table socket act reply s mid t before after first later phase final
    entry ready start finish fixed returned address byte peer
  have closed : Finished api g table socket s t (before ++ after) (first ++ later) :=
    ⟨final, start.append finish, returned⟩
  obtain ⟨_, _, _, _, _, observed⟩ := returned_reference entry ready closed fixed
  have grant o (seen : o ∈ before ++ after) :=
    grant_expected entry reply o (observed ▸ seen)
  exact ⟨start.commute entry peer (fun o seen => grant o (List.mem_append_left _ seen)),
    finish.commute entry peer (fun o seen => grant o (List.mem_append_right _ seen))⟩

private theorem childPeer : ChildConcurrency := by
  intro api g table socket act reply s start mid finish t before after first later phase final childBefore childAfter
    entry ready pre childPC away left right childReturn post fixed returned address byte peer
  have child := (left.append right).finish childReturn
  have call : Edge api g table socket s.rip (continuation s) phase start
      ((childBefore ++ childAfter).map Observation.child) [] phase finish :=
    .child away childPC child
  have path := pre.append (.extend call post)
  let trace := before ++ ((childBefore ++ childAfter).map Observation.child ++ after)
  have closed : Finished api g table socket s t trace (first ++ later) := ⟨final, path, returned⟩
  obtain ⟨_, _, _, _, _, observed⟩ := returned_reference entry ready closed fixed
  have allowed o (seen : o ∈ trace) := grant_expected entry reply o (observed ▸ seen)
  have childAccess o (seen : o ∈ childBefore ++ childAfter) :=
    allowed (.child o) (List.mem_append_right _ (List.mem_append_left _ (List.mem_map_of_mem seen)))
  have valid := entry.textValid (childCode s.rip) (by simp [textRegions])
  exact ⟨pre.commute entry peer (fun o seen => allowed o (List.mem_append_left _ seen)),
    commute_child byte peer valid left (fun o seen => childAccess o (List.mem_append_left _ seen)),
    commute_child byte peer valid right (fun o seen => childAccess o (List.mem_append_right _ seen)),
    post.commute entry peer (fun o seen => allowed o (List.mem_append_right _ (List.mem_append_right _ seen)))⟩

private theorem cancelPeer : CancelledConcurrency := by
  intro api g table socket a p s trace reason entry terminal address byte peer
  have observed := (terminal.canonical entry (terminal.nonempty entry)).1
  cases terminal with
  | @atSend issued before reason path away native =>
    have allowed o (seen : o ∈ before ++ [.send issued.rip (arguments issued) issued.regs.rsp]) :=
      grant_observed_send entry o (observed ▸ seen)
    have shifted := path.commute (byte := byte) entry peer (fun o seen => allowed o (List.mem_append_left _ seen))
    have patchedContinuation : continuation (patch s address byte) = continuation s := by
      apply patch_readN
      intro i fit eq
      have region := entry.dataValid (Linux.returnSlot s.regs.rsp) (by simp [inputRegions])
      have inside := Discv5.Bucket.X86_64.offset_in region fit
      exact peer.2.2.1 ⟨Linux.returnSlot s.regs.rsp, by simp [inputRegions], eq ▸ inside⟩
    rw [← patchedContinuation] at shifted away
    have sendAllowed := allowed _ (List.mem_append_right _ (List.mem_singleton_self _))
    exact .atSend (before := patch issued address byte) shifted away (Commute.cancel peer sendAllowed native)

private theorem gotSample : GOTSample := by
  intro base api name s live pc slot canonical
  have instruction : (Site.wrapper (importSite name)).instruction = importCall name := by
    cases name <;> rfl
  rw [instruction]
  exact import_call_step base name s (api.address name) live pc slot canonical

private theorem localPublic : ReturningPublic :=
  fun left right ready peerReady pub run again fixed peerFixed =>
    (returning_disclosure left right ready peerReady pub run again fixed peerFixed).1

private theorem terminalPublic : CancelledPublic :=
  fun left right pub run again =>
    cancelled_public left right pub (run.nonempty left) (again.nonempty right) run again

theorem prove : Equal requirements where
  reference := by
    intro api g table socket act reply s t trace effects entry ready finished fixed
    obtain ⟨event, _, output, reference, _, _⟩ := returned_reference entry ready finished fixed
    exact ⟨event, output, reference⟩
  abi := by
    intro api g table socket act reply s t trace effects entry ready finished fixed
    obtain ⟨_, ret, _, _, _, _⟩ := returned_reference entry ready finished fixed
    obtain ⟨_, path, _⟩ := finished
    exact ⟨ret.live, ret.pc, ret.stack, ret.restored, path.ambient⟩
  memorySafety := by
    constructor
    · intro api g table socket act reply s t trace effects entry ready finished fixed
      obtain ⟨_, ret, _, _, _, observed⟩ := returned_reference entry ready finished fixed
      exact ⟨fun o seen => grant_expected entry reply o (observed ▸ seen), ret.frame⟩
    · intro api g table socket a p s trace reason entry terminal o seen
      exact grant_observed_send entry o ((terminal.canonical entry (terminal.nonempty entry)).1 ▸ seen)
  termination := by
    constructor
    · intro api g table socket act reply s entry ready
      obtain ⟨trace, effects, t, _, finished, fixed, count, _, _, _, _⟩ := returns_canonical entry reply ready
      obtain ⟨phase, path, returned⟩ := finished
      let closed : Finished api g table socket s t trace effects := ⟨phase, path, returned⟩
      refine ⟨t, trace, effects, closed, fixed, count, ?_, ?_⟩
      · intro u alternate newEffects next peerFixed
        obtain ⟨_, nextPath, nextReturned⟩ := next
        obtain ⟨observed, operations, _, state⟩ :=
          nextPath.unique (disjointPC entry) reply path peerFixed fixed nextReturned returned
        exact ⟨state, observed, operations⟩
      · exact fun _ before => Nat.le_trans (before.bound entry closed fixed) count
    · intro api g table socket a p s entry nonempty enabled reason
      obtain ⟨trace, terminal, length, _⟩ := cancellation_reachable entry nonempty enabled reason
      exact ⟨trace, terminal, length⟩
  concurrency := ⟨returnPeer, childPeer, cancelPeer, gotSample⟩
  publicTrace := ⟨localPublic, terminalPublic⟩
  disclosure := ⟨returning_disclosure, terminalPublic⟩
  timing := by
    intro cost api peer g h table peerTable socket other act next s u t v trace alternate
      effects otherEffects reply otherReply entry otherEntry ready peerReady same run peerRun fixed peerFixed
    rw [localPublic entry otherEntry ready peerReady same run peerRun fixed peerFixed]
  effects := by
    constructor
    · intro api g table socket act reply s t trace effects entry ready finished fixed
      refine ⟨delivered entry ready finished finished fixed entry.owns, ?_⟩
      intro descriptor replacement peer
      obtain ⟨phase, path, returned⟩ := finished
      exact delivered entry ready ⟨phase, path, returned⟩ ⟨phase, path.peer descriptor replacement peer, returned⟩
        fixed (peer_preserves_ownership entry.owns peer)
    · intro api g table socket a p s trace reason entry terminal
      refine ⟨entry.owns, ?_⟩
      cases terminal with
      | atSend before away native =>
        exact ⟨_, _, before, rfl, native, fun fd replacement peer =>
          .atSend (before.peer fd replacement peer) away (native_send_peer native fd replacement peer)⟩

end Discv5.ShellSend.X86_64.MacOS

theorem X86_64.MacOS.discv5_shell_send.equal :
    Discv5.Baseline.Equal Discv5.ShellSend.X86_64.MacOS.requirements :=
  Discv5.ShellSend.X86_64.MacOS.prove
