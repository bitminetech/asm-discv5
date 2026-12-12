import Proofs.Discv5ShellSendX86_64MacOSError

namespace Discv5.ShellSend.X86_64.MacOS

open X86 Discv5.Baseline
open Discv5.Bucket.X86_64 (offset_in)
open Discv5.ShellSockaddr.X86_64 (Completed)

set_option maxRecDepth 6500
set_option maxHeartbeats 1500000

structure DisjointPC (base : Val) (api : APIs) : Prop where
  wrapperChild : ∀ site : Site, site.address base ≠ childPC base
  wrapperOS : ∀ (site : Site) (name : Import), site.address base ≠ api.address name
  childOS : ∀ name : Import, childPC base ≠ api.address name
  imports : api.sendto ≠ api.errno

theorem disjointPC {api g table socket act s} (entry : ScopedEntry api g table socket act s) :
    DisjointPC s.rip api := by
  have slot (site : Site) : (wrapperCode s.rip).Contains (site.address s.rip) := by
    cases site with
    | wrapper i =>
      simpa only [Site.region, Site.blockBase, Site.blockImage, wrapperCode, BitVec.add_zero] using
        entry.site_byte (.wrapper i) 0 (Site.positive (.wrapper i))
  have child : (childCode s.rip).Contains (childPC s.rip) := by
    have ok := entry.textValid (childCode s.rip) (by simp [textRegions])
    simpa only [childCode, BitVec.add_zero] using offset_in ok (i := 0) (by change 0 < Discv5.ShellSockaddr.X86_64.Profile.macosImage.length; decide)
  have separate := (List.pairwise_cons.mp entry.codePairwise).1 (childCode s.rip) (by simp)
  have outside (name : Import) (r : Region) (member : r ∈ textRegions s.rip) :
      ¬r.Contains (api.address name) :=
    (entry.outsideReturns _ (by cases name <;> simp [APIs.address])).2.2 _ member
  have distinct := entry.distinctReturns
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or] at distinct
  exact ⟨fun site same => separate _ (slot site) (same ▸ child),
    fun site name same => outside name _ (by simp [textRegions]) (same ▸ slot site),
    fun name same => outside name _ (by simp [textRegions]) (same ▸ child), distinct.2.1⟩

private theorem wrapper_offsets_injective (i j : WrapperSite) :
    BitVec.ofNat 64 eagerOffsets[i.val]! = BitVec.ofNat 64 eagerOffsets[j.val]! → i = j := by
  revert i j
  decide +kernel

theorem Site.unique (a b : Site) (base : Val) (same : a.address base = b.address base) : a = b := by
  cases a with
  | wrapper i =>
    cases b with
    | wrapper j =>
      apply congrArg Site.wrapper
      exact wrapper_offsets_injective _ _ ((BitVec.add_right_inj base).mp same)

def Compatible (c : Completion) (effects : List (Request × Completion)) : Prop :=
  ∀ effect ∈ effects, effect.2 = c

theorem Compatible.head {c : Completion} {front tail : List (Request × Completion)}
    (good : Compatible c (front ++ tail)) : Compatible c front :=
  fun e seen => good e (List.mem_append_left _ seen)

theorem Compatible.tail {c : Completion} {front tail : List (Request × Completion)}
    (good : Compatible c (front ++ tail)) : Compatible c tail :=
  fun e seen => good e (List.mem_append_right _ seen)

theorem Edge.unique {api g table socket base stop p s a b x y q r t u}
    (separate : DisjointPC base api) (reply : Completion)
    (first : Edge api g table socket base stop p s a x q t)
    (second : Edge api g table socket base stop p s b y r u)
    (aReply : Compatible reply x) (bReply : Compatible reply y) :
    a = b ∧ x = y ∧ q = r ∧ t = u := by
  cases first with
  | instruction i _ _ pc _ eval =>
    cases second with
    | instruction j _ _ nextPC _ nextEval =>
      obtain rfl := i.unique j base (pc.symm.trans nextPC)
      exact ⟨rfl, rfl, rfl, eval.symm.trans nextEval⟩
    | child _ childPC _ => exact (separate.wrapperChild i (pc.symm.trans childPC)).elim
    | send _ sent =>
      cases sent with
      | returns _ atAPI => exact (separate.wrapperOS i .sendto (pc.symm.trans atAPI)).elim
    | errno _ error =>
      cases error with
      | returns atAPI => exact (separate.wrapperOS i .errno (pc.symm.trans atAPI)).elim
  | child _ pc child =>
    cases second with
    | instruction i _ _ atSite _ _ => exact (separate.wrapperChild i (atSite.symm.trans pc)).elim
    | child _ _ another =>
      obtain ⟨rfl, rfl⟩ := child.unique another
      exact ⟨rfl, rfl, rfl, rfl⟩
    | send _ sent =>
      cases sent with
      | returns _ atAPI => exact (separate.childOS .sendto (pc.symm.trans atAPI)).elim
    | errno _ error =>
      cases error with
      | returns atAPI => exact (separate.childOS .errno (pc.symm.trans atAPI)).elim
  | @send _ _ actual _ sent =>
    cases sent with
    | returns _ atAPI =>
      cases second with
      | instruction i _ _ pc _ _ => exact (separate.wrapperOS i .sendto (pc.symm.trans atAPI)).elim
      | child _ pc _ => exact (separate.childOS .sendto (pc.symm.trans atAPI)).elim
      | @send _ _ another _ sentAgain =>
        obtain rfl : actual = another :=
          (aReply (asRequest s socket, actual) (by simp)).trans
            (bReply (asRequest s socket, another) (by simp)).symm
        cases sentAgain
        exact ⟨rfl, rfl, rfl, rfl⟩
  | errno _ err =>
    cases err with
    | returns atAPI =>
      cases second with
      | instruction i _ _ pc _ _ => exact (separate.wrapperOS i .errno (pc.symm.trans atAPI)).elim
      | child _ pc _ => exact (separate.childOS .errno (pc.symm.trans atAPI)).elim
      | errno _ errAgain =>
        cases errAgain
        exact ⟨rfl, rfl, rfl, rfl⟩

theorem Replay.unique {api g table socket base stop p s a b x y q r t u}
    (separate : DisjointPC base api) (reply : Completion)
    (first : Replay api g table socket base stop p s a x q t)
    (second : Replay api g table socket base stop p s b y r u)
    (aReply : Compatible reply x) (bReply : Compatible reply y)
    (ends : t.rip = stop) (alsoEnds : u.rip = stop) :
    a = b ∧ x = y ∧ q = r ∧ t = u := by
  induction first generalizing b y r u with
  | empty =>
    cases second with
    | empty => exact ⟨rfl, rfl, rfl, rfl⟩
    | extend edge _ => exact (edge.away ends).elim
  | extend edge run ih =>
    cases second with
    | empty => exact (edge.away alsoEnds).elim
    | extend next suffix =>
      obtain ⟨rfl, rfl, rfl, rfl⟩ := edge.unique separate reply next aReply.head bReply.head
      obtain ⟨rfl, rfl, rfl, rfl⟩ := ih suffix aReply.tail bReply.tail ends alsoEnds
      exact ⟨rfl, rfl, rfl, rfl⟩

end Discv5.ShellSend.X86_64.MacOS
