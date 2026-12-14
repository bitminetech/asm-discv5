import Proofs.Discv5ShellSendX86_64WindowsNativePeer

namespace Discv5.ShellSend.X86_64.Windows
open X86
open Discv5.ShellSend.X86_64.Linux (patch)

private theorem completed_segment {base stop s t events}
    (run : Discv5.ShellSockaddr.X86_64.Completed .windows base stop s events t) :
    Discv5.ShellSockaddr.X86_64.Segment .windows base stop s events t ∧ t.rip = stop := by
  induction run with
  | returned pc => exact ⟨.nil _, pc⟩
  | next live away fetch _ ih => exact ⟨.next live away fetch ih.1, ih.2⟩

theorem Edge.commute {api g table socket initial act a byte s t p q trace effects}
    (entry : ScopedEntry api g table socket act initial)
    (peer : Peer api g initial act a)
    (run : Edge api g table socket initial.rip (continuation initial) p s trace effects q t)
    (allowed : ∀ o ∈ trace, Granted api g table socket initial act o) :
    Edge api g table socket initial.rip (continuation initial) p (patch s a byte) trace effects q (patch t a byte) := by
  cases run with
  | instruction site live away pc encoded exec =>
    cases site with
    | wrapper i =>
      have grant := allowed _ (List.mem_singleton_self _)
      obtain ⟨observed, stepEq⟩ := patch_user i s a byte live (peer_read peer grant.2.1)
        (peer_write peer grant.2.2)
      have fetched := patch_fetch (s := s) (site := .wrapper i) (byte := byte) peer
        (fun j fit => pc.symm ▸ ⟨_, (Site.wrapper i).codeMem initial.rip, entry.site_byte (.wrapper i) j fit⟩)
      change Edge api g table socket initial.rip (continuation initial) p (patch s a byte)
        [.ordinary (observe s (siteInstr i))] [] p (patch t a byte)
      rw [← observed]
      exact .instruction (.wrapper i) live away pc (fetched.trans encoded)
        (stepEq.trans (congrArg (fun v => patch v a byte) exec))
    | thunk name =>
      have grant := allowed _ (List.mem_singleton_self _)
      obtain ⟨observed, stepEq⟩ := patch_thunk name s a byte live (peer_read peer grant.2.1)
      have fetched := patch_fetch (s := s) (site := .thunk name) (byte := byte) peer
        (fun j fit => pc.symm ▸ ⟨_, (Site.thunk name).codeMem initial.rip, entry.site_byte (.thunk name) j fit⟩)
      change Edge api g table socket initial.rip (continuation initial) p (patch s a byte)
        [.ordinary (observe s (thunkInstr name))] [] p (patch t a byte)
      rw [← observed]
      exact .instruction (.thunk name) live away pc (fetched.trans encoded)
        (stepEq.trans (congrArg (fun v => patch v a byte) exec))
  | child away pc done =>
    obtain ⟨child, returned⟩ := completed_segment done
    have path := commute_child byte peer (entry.textValid _ (by simp [textRegions])) child
      (fun o seen => allowed (.child o) (List.mem_map_of_mem seen))
    exact .child away pc (path.finish returned)
  | send away native =>
    have grant := allowed _ (List.mem_singleton_self _)
    have request := patch_request (byte := byte) peer grant
    have args := patch_arguments (s := s) (byte := byte) peer grant.2.2.2.2.2.2.2.2.2
    rw [← request, ← args]
    exact .send (s := patch s a byte) away (Commute.send peer grant native)
  | error away native =>
    exact .error (s := patch s a byte) away (Commute.error peer (allowed _ (List.mem_singleton_self _)) native)

theorem Replay.commute {api g table socket initial act a byte s t p q trace effects}
    (entry : ScopedEntry api g table socket act initial)
    (peer : Peer api g initial act a)
    (run : Replay api g table socket initial.rip (continuation initial) p s trace effects q t)
    (allowed : ∀ o ∈ trace, Granted api g table socket initial act o) :
    Replay api g table socket initial.rip (continuation initial) p (patch s a byte) trace effects q (patch t a byte) := by
  induction run with
  | empty => exact .empty _ _
  | extend edge _ ih =>
    exact .extend (edge.commute entry peer (fun o seen => allowed o (List.mem_append_left _ seen)))
      (ih (fun o seen => allowed o (List.mem_append_right _ seen)))

end Discv5.ShellSend.X86_64.Windows
