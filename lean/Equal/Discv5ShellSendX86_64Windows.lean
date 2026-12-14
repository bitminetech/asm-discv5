import Requirements.Discv5ShellSendX86_64Windows

namespace Discv5.ShellSend.X86_64.Windows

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

private theorem localPublic : ReturningPublic :=
  fun left right ready peerReady pub run again fixed peerFixed =>
    (returning_disclosure left right ready peerReady pub run again fixed peerFixed).1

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
    intro api g table socket act reply s t trace effects entry ready finished fixed
    obtain ⟨_, ret, _, _, _, observed⟩ := returned_reference entry ready finished fixed
    exact ⟨fun o seen => grant_expected entry reply o (observed ▸ seen), ret.frame⟩
  termination := fun _ _ _ _ _ reply _ entry ready => termination entry reply ready
  concurrency := ⟨returnPeer, childPeer, fun base api name s =>
    jump_import base name s (api.address name)⟩
  publicTrace := localPublic
  disclosure := returning_disclosure
  timing := by
    intro cost api peer g h table peerTable socket other act next s u t v trace alternate
      effects otherEffects reply otherReply entry otherEntry ready peerReady same run peerRun fixed peerFixed
    rw [localPublic entry otherEntry ready peerReady same run peerRun fixed peerFixed]
  effects := by
    intro api g table socket act reply s t trace effects entry ready finished fixed
    refine ⟨delivered entry ready finished finished fixed entry.owns, ?_⟩
    intro descriptor replacement peer
    obtain ⟨phase, path, returned⟩ := finished
    exact delivered entry ready ⟨phase, path, returned⟩ ⟨phase, path.peer descriptor replacement peer, returned⟩
      fixed (peer_preserves_ownership entry.owns peer)

end Discv5.ShellSend.X86_64.Windows

theorem X86_64.Windows.discv5_shell_send.equal :
    Discv5.Baseline.Equal Discv5.ShellSend.X86_64.Windows.requirements :=
  Discv5.ShellSend.X86_64.Windows.prove
