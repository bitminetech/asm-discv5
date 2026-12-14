import Proofs.Discv5ShellSendX86_64WindowsComplete

namespace Discv5.ShellSend.X86_64.Windows

open X86 Discv5.Baseline
open Discv5.Bucket.X86_64 (offset_in)
open Discv5.ShellSockaddr.X86_64 (Completed)

set_option maxRecDepth 6500
set_option maxHeartbeats 1500000

structure DisjointPC (base : Val) (api : APIs) : Prop where
  wrapperChild : ∀ site : Site, site.address base ≠ childPC base
  wrapperOS : ∀ (site : Site) (name : Import), site.address base ≠ api.address name
  childOS : ∀ name : Import, childPC base ≠ api.address name
  imports : api.sendto ≠ api.lastError

theorem disjointPC {api g table socket act s} (entry : ScopedEntry api g table socket act s) :
    DisjointPC s.rip api := by
  have slot (site : Site) : (site.region s.rip).Contains (site.address s.rip) := by
    simpa only [BitVec.add_zero] using entry.site_byte site 0 site.positive
  have child : (childCode s.rip).Contains (childPC s.rip) := by
    have ok := entry.textValid (childCode s.rip) (by simp [textRegions])
    simpa only [childCode, BitVec.add_zero] using offset_in ok (i := 0) (by change 0 < Discv5.ShellSockaddr.X86_64.Profile.windowsImage.length; decide)
  have separate (site : Site) : (site.region s.rip).Disjoint (childCode s.rip) := by
    have p := List.pairwise_cons.mp entry.codePairwise
    cases site with
    | wrapper i => exact p.1 _ (by simp)
    | thunk n =>
      have h := (List.pairwise_cons.mp p.2).1 (thunkCode s.rip n) (by cases n <;> simp)
      cases n <;> exact fun a x y => h a y x
  have outside (name : Import) (r : Region) (member : r ∈ textRegions s.rip) :
      ¬r.Contains (api.address name) :=
    (entry.outsideReturns _ (by cases name <;> simp [APIs.address])).2.2 _ member
  have distinct := entry.distinctReturns
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or] at distinct
  exact ⟨fun site same => separate site _ (slot site) (same ▸ child),
    fun site name same => outside name _ (site.codeMem s.rip) (same ▸ slot site),
    fun name same => outside name _ (by simp [textRegions]) (same ▸ child), distinct.2.1⟩

private def disp : Site → Val
  | .wrapper i => BitVec.ofNat 64 windowsOffsets[i.val]!
  | .thunk n => BitVec.ofNat 64 (callOffset n) + 5 + rel32 n

private theorem add_disp (base : Val) (i : Site) : i.address base = base + disp i := by
  cases i <;> simp [Site.address, disp, thunkPC, returnPC, BitVec.add_assoc]

theorem Site.unique (a b : Site) (base : Val) (same : a.address base = b.address base) : a = b := by
  rw [add_disp, add_disp, BitVec.add_right_inj] at same
  revert same
  cases a with
  | wrapper i =>
    cases b with
    | wrapper j => revert i j; decide +kernel
    | thunk n => cases n <;> revert i <;> decide +kernel
  | thunk n =>
    cases b with
    | wrapper j => cases n <;> revert j <;> decide +kernel
    | thunk m => cases n <;> cases m <;> decide +kernel

theorem Edge.away {api g table socket base stop p s trace effects q t}
    (edge : Edge api g table socket base stop p s trace effects q t) : s.rip ≠ stop := by
  cases edge with
  | instruction _ _ away => exact away
  | child away => exact away
  | send away => exact away
  | error away => exact away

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
      exact (separate.wrapperOS i .sendto (pc.symm.trans sent.2.1)).elim
    | error _ error =>
      exact (separate.wrapperOS i .lastError (pc.symm.trans error.2.1)).elim
  | child _ pc child =>
    cases second with
    | instruction i _ _ atSite _ _ => exact (separate.wrapperChild i (atSite.symm.trans pc)).elim
    | child _ _ another =>
      obtain ⟨rfl, rfl⟩ := child.unique another
      exact ⟨rfl, rfl, rfl, rfl⟩
    | send _ sent =>
      exact (separate.childOS .sendto (pc.symm.trans sent.2.1)).elim
    | error _ error =>
      exact (separate.childOS .lastError (pc.symm.trans error.2.1)).elim
  | @send _ _ actual _ sent =>
    have atAPI := sent.2.1
    ·
      cases second with
      | instruction i _ _ pc _ _ => exact (separate.wrapperOS i .sendto (pc.symm.trans atAPI)).elim
      | child _ pc _ => exact (separate.childOS .sendto (pc.symm.trans atAPI)).elim
      | @send _ _ another _ sentAgain =>
        obtain rfl : actual = another :=
          (aReply (asRequest s socket, actual) (by simp)).trans
            (bReply (asRequest s socket, another) (by simp)).symm
        exact ⟨rfl, rfl, rfl, sent.2.2.2.2.2.trans sentAgain.2.2.2.2.2.symm⟩
  | error _ err =>
    have atAPI := err.2.1
    ·
      cases second with
      | instruction i _ _ pc _ _ => exact (separate.wrapperOS i .lastError (pc.symm.trans atAPI)).elim
      | child _ pc _ => exact (separate.childOS .lastError (pc.symm.trans atAPI)).elim
      | error _ errAgain =>
        exact ⟨rfl, rfl, rfl, err.2.2.2.trans errAgain.2.2.2.symm⟩

theorem Replay.unique_at {api g table socket base stop p s a b x y q r t u target}
    (separate : DisjointPC base api) (reply : Completion)
    (first : Replay api g table socket base stop p s a x q t)
    (second : Replay api g table socket base stop p s b y r u)
    (aReply : Compatible reply x) (bReply : Compatible reply y)
    (ends : t.rip = target) (alsoEnds : u.rip = target)
    (cut : ∀ {k l v w trace effects}, v.rip = target →
      Edge api g table socket base stop k v trace effects l w → Compatible reply effects → False) :
    a = b ∧ x = y ∧ q = r ∧ t = u := by
  induction first generalizing b y r u with
  | empty =>
    cases second with
    | empty => exact ⟨rfl, rfl, rfl, rfl⟩
    | extend edge _ => exact (cut ends edge bReply.head).elim
  | extend edge run ih =>
    cases second with
    | empty => exact (cut alsoEnds edge aReply.head).elim
    | extend next suffix =>
      obtain ⟨rfl, rfl, rfl, rfl⟩ := edge.unique separate reply next aReply.head bReply.head
      obtain ⟨rfl, rfl, rfl, rfl⟩ := ih suffix aReply.tail bReply.tail ends alsoEnds
      exact ⟨rfl, rfl, rfl, rfl⟩

theorem Replay.unique {api g table socket base stop p s a b x y q r t u}
    (separate : DisjointPC base api) (reply : Completion)
    (first : Replay api g table socket base stop p s a x q t)
    (second : Replay api g table socket base stop p s b y r u)
    (aReply : Compatible reply x) (bReply : Compatible reply y)
    (ends : t.rip = stop) (alsoEnds : u.rip = stop) :
    a = b ∧ x = y ∧ q = r ∧ t = u :=
  first.unique_at separate reply second aReply bReply ends alsoEnds fun atStop edge _ => edge.away atStop

end Discv5.ShellSend.X86_64.Windows
