import ImportedProofs.Discv5ENRDecode.RISCV64.VerifyReplay

namespace Discv5.ENRDecode.RISCV64

open LeanRV64D LeanRV64D.Functions
open Crypto.RISCV64 Crypto.RISCV64.SailPort
open Discv5.Reseed.RISCV64
open Discv5.LogDistance.RISCV64 (Site Encoding)
open Discv5.RISCV64.LinuxRAM (RAMFrame mappedBytes)
open Crypto.AES128CTR.RISCV64 (validAES)

set_option maxRecDepth 65536
set_option maxHeartbeats 5000000


namespace Verifier

open Crypto.RISCV64.Linked (Replay)
open Crypto.HMACSHA256.RISCV64 (allPerm_eq_of_perm within_scope)
open Crypto.Baseline (BorrowScope CallAccess)
open Discv5.Imported.Secp256k1PointAffine.RISCV64 (UserPeerTrace only_fetch replay_frame write_event
    view_octets view_scoped view_rights replay_transport)
open Discv5.IDVerify.Supplier.RISCV64
  (Entry CallableEntry images scope NativeResult acceptedBound stack destination fetchRegion SamePublic CurveConstants borrowedView)

variable {s t u : CPU} {layout : TranslatedMemory} {ram : Addr → Prop}
  {start m out : RegisterMachine} {groups : List (List Access)}
  {peers : List (Option (PeerWrite layout ram))}

def Authorized (u : CPU) (groups : List (List Access)) : Prop :=
  ∀ step ∈ groups, ∀ a ∈ step, CallAccess (scope u) (memoryEvent a)

structure Path (u : CPU) (groups : List (List Access)) (t : CPU) : Prop where
  entry : CallableEntry u
  replay : Replay (images u.pc) u groups t
  access : Authorized u groups
  returned : t.pc = u.reg 1
  fixed : PlatformRegs u t

theorem complete (h : CallableEntry u) (curve : CurveConstants u) :
    ∃ groups t, Path u groups t ∧ NativeResult u t ∧ groups.length ≤ acceptedBound := by
  obtain ⟨t, groups, replay, result, bound, access⟩ := h.serial_owned curve
  have fixed : PlatformRegs u t := by
    rintro r (rfl | rfl)
    · exact result.gp
    · exact result.tp
  exact ⟨groups,t,⟨h,replay,access,result.result.pc,fixed⟩,result.result,bound⟩

theorem paired (h : CallableEntry u) (k : CallableEntry s) (same : SamePublic u s)
    (left : CurveConstants u) (right : CurveConstants s) :
    ∃ groups a b, Path u groups a ∧ Path s groups b := by
  have a := same.in_view
  have b := k.in_view.invocation right.in_view
  rw [← a.pc] at b
  obtain ⟨l,r,events,lp,rp⟩ := (h.in_view.invocation left.in_view).paired b a.call
  rw [a.pc] at rp
  have pa := h.in_view.publish left.in_view lp
  have pb := k.in_view.publish right.in_view rp
  have p := Discv5.IDVerify.Supplier.RISCV64.verifyPath lp
  have q := Discv5.IDVerify.Supplier.RISCV64.verifyPath rp
  have ownedA := p.borrowed_accesses (view_scoped (scope u) u)
  have ownedB := q.borrowed_accesses (view_scoped (scope s) s)
  obtain ⟨_, runA, agreeA⟩ := replay_transport p (view_octets (scope u) u) (view_rights (scope u) u)
  obtain ⟨_, runB, agreeB⟩ := replay_transport q (view_octets (scope s) s) (view_rights (scope s) s)
  refine ⟨events,_,_,⟨h,runA,ownedA,agreeA.pc.symm.trans pa.pc,?_⟩,
    ⟨k,runB,ownedB,agreeB.pc.symm.trans pb.pc,?_⟩⟩
  · intro j hj
    exact (show _ = l.reg j by simp only [CPU.reg,agreeA.registers]).trans (pa.platform j hj)
  · intro j hj
    exact (show _ = r.reg j by simp only [CPU.reg,agreeB.registers]).trans (pb.platform j hj)

theorem Path.frame (h : Path u groups t) (p : Addr)
    (away : ¬(stack u).Contains p) (outside : ¬(Discv5.IDVerify.Supplier.RISCV64.destination u).Contains p) :
    t.mem.cells p = u.mem.cells p := by
  apply replay_frame h.replay p
  intro group inTrace a inGroup writing
  exact ((h.access group inTrace a inGroup).2.1 p (write_event writing)).elim away outside

private theorem no_early_return (entry : Entry u) (path : Replay (images u.pc) s groups t) :
    ∀ step ∈ groups, ∀ width, Access.fetch (u.reg 1) width ∉ step := by
  induction path with
  | nil => simp
  | @step before after r op rest fetched _ _ ih =>
    intro step member width hit
    rcases List.mem_cons.mp member with rfl | later
    · obtain ⟨pc, _⟩ := only_fetch hit
      have inside := entry.fetch_inside fetched
      rw [← pc] at inside
      exact entry.outLink inside
    · exact ih step later width hit

structure Native (layout : TranslatedMemory) (ram : Addr → Prop) (m : RegisterMachine)
    (peers : List (Option (PeerWrite layout ram))) (link : Addr) (groups : List (List Access))
    (out : RegisterMachine) : Prop where
  trace : ∃ instructions, UserPeerTrace layout ram m peers groups instructions out
  observed : ∀ a ∈ groups.flatten.flatMap nativeObservation, a.Within layout.observed
  first : ∀ step ∈ groups, ∀ width, Access.fetch link width ∉ step
  effects : NativeEffects m out

theorem Path.schedule (path : Path u groups t) (platform : PeerPlatform layout ram start s)
    (here : Live layout ram start s m u)
    (covered : ∀ a, (scope u).protected a → layout.observed a)
    (time : peers.length = groups.length) :
    ∃ out, Native layout ram m peers (u.reg 1) groups out ∧ Live layout ram start s out t := by
  have h := path.entry
  have exec (r) : s.mem.canExec (fetchRegion u.pc r).base (fetchRegion u.pc r).bytes = true :=
    (allPerm_eq_of_perm here.perms (·.x) _ _).trans (h.fetch r)
  obtain ⟨out, ins, trace, live, effects⟩ := effectful_replay path.replay h.geometry.loaded
    path.fixed (fun r i hi => covered _ (.inl (.inl (h.geometry.code_within r i
      (by change i < Crypto.Keccak256.byteLength ((images u.pc).bytes r) + 2; omega)))))
    (h.geometry.executable .main).align exec platform here peers time
  refine ⟨out, ⟨⟨ins, trace⟩, ?_, no_early_return h.geometry path.replay, effects⟩, live⟩
  let parent : BorrowScope := ⟨layout.observed, layout.observed⟩
  have widened (group) (member : group ∈ groups) (a) (seen : a ∈ group) :
      CallAccess parent (memoryEvent a) := by
    have loan := path.access group member a seen
    exact ⟨fun p hit => .inl (covered p (loan.1 p hit)), fun p hit => covered p (.inr (loan.2.1 p hit)), loan.2.2⟩
  intro a seen
  obtain ⟨raw, found, granule⟩ := List.mem_flatMap.mp seen
  obtain ⟨group, listed, rawSeen⟩ := List.mem_flatten.mp found
  have safe := within_scope (trace.native_loan (parent := parent) (fun _ hit => .inl hit)
    widened group listed raw rawSeen a granule)
  exact fun i fit => (safe i fit).elim id id

end Verifier

end Discv5.ENRDecode.RISCV64
