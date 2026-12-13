import ImportedProofs.Secp256k1Decompress.X86_64.Serial
import ImportedProofs.Secp256k1Decompress.X86_64.WrapperPublic
import ImportedProofs.Secp256k1Decompress.X86_64.PublishPublic

namespace Discv5.Imported.Secp256k1Decompress.X86_64

open X86
open Crypto.Baseline (Authority KeepsBorrowed)
open Crypto.HMACSHA256.X86_64 (ScopedAuthority)
open Crypto.ChaCha20.X86_64 (execute)
open Crypto.P256.PointLoad.X86_64 (parentTrace)
open Crypto.X86_64 (Environment Event)
open Crypto.X86_64.Linked (LinkedSchedule LinkedReplay)
open Secp256k1LiftX (liftX)
open Secp256k1LiftX.X86_64 (PublicInputs returnPC schedule_prefix)
open Secp256k1PointAffine.X86_64 (native_trace_public)

private theorem SamePublic.lift {s t : Cpu} {a b : Authority} (same : SamePublic s t)
    (h : Entry s a) (k : Entry t b) (hs : ScopedAuthority (scope s) a) (ht : ScopedAuthority (scope t) b) :
    PublicInputs (liftState s) (liftState t) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, BitVec.eq_of_toNat_eq ?_, ?_⟩
  · rw [h.lift_args.target, k.lift_args.target, same.pc]
  · rw [h.lift_args.stack, k.lift_args.stack, same.sp]
  · rw [h.lift_args.work, k.lift_args.work, same.sp]
  · rw [h.lift_args.input, k.lift_args.input, same.input]
  · rw [h.lift_link, k.lift_link, same.pc]
  · rw [h.lift_tag hs, k.lift_tag ht, same.tag]
  · apply Crypto.P256.PointLoad.words_value_injective
    rw [h.lift_coordinate hs, k.lift_coordinate ht, same.coordinate]

theorem SamePublic.lift_trace {s t p q : Cpu} {a b : Authority} {left right : List Event}
    (same : SamePublic s t) (h : Entry s a) (k : Entry t b)
    (hs : ScopedAuthority (scope s) a) (ht : ScopedAuthority (scope t) b)
    (e : LiftReturned s p) (f : LiftReturned t q)
    (one : LiftTrace s p a left) (two : LiftTrace t q b right) : left = right := by
  obtain ⟨x, rfl, l⟩ := one
  obtain ⟨y, rfl, r⟩ := two
  have cs := h.admit_lift hs
  have ct := k.admit_lift ht
  obtain ⟨events, first, second, ls, rs, lp, rp, _⟩ := (same.lift h k hs ht).serial cs ct
  have lreturn : p.rip = returnPC (liftState s) := e.pc.trans h.lift_link.symm
  have rreturn : q.rip = returnPC (liftState t) := f.pc.trans k.lift_link.symm
  have ltrace := (schedule_prefix (env := idle (scope s)) cs.image cs.returnOutside
    (idle_replay ls 0) lp (idle_replay l 0)).2 lreturn
  have rtrace := (schedule_prefix (env := idle (scope t)) ct.image ct.returnOutside
    (idle_replay rs 0) rp (idle_replay r 0)).2 rreturn
  rw [ltrace.1, rtrace.1, lift_prefix_public same h.live k.live]

theorem SamePublic.reject_trace {s t : Cpu} {a b : Authority} {left right : List Event}
    (same : SamePublic s t) (h : Entry s a) (k : Entry t b)
    (hs : ScopedAuthority (scope s) a) (ht : ScopedAuthority (scope t) b)
    (one : RejectedTrace s a left) (two : RejectedTrace t b right) : left = right := by
  obtain ⟨u, x, p, seenL, l, rfl⟩ := one
  obtain ⟨v, y, q, seenR, r, rfl⟩ := two
  have rips : u.rip = v.rip := by rw [p.pc, q.pc, same.pc]
  have ldispatch := dispatch_effect p.pc p.live (h.near 0xc1 (by decide))
  have rdispatch := dispatch_effect q.pc q.live (k.near 0xc1 (by decide))
  have ends : (execute dispatch u).rip = (execute dispatch v).rip := by
    rw [ldispatch.pc, rdispatch.pc, l, r, same.pc]
  have stackEquality : (execute dispatch u).regs.get .rsp = (execute dispatch v).regs.get .rsp := by
    rw [ldispatch.regs, rdispatch.regs, p.stack, q.stack, same.sp]
  rw [same.lift_trace h k hs ht p q seenL seenR, dispatch_public rips p.live q.live,
    leave_public ends stackEquality ldispatch.live rdispatch.live]

theorem SamePublic.affine_trace {s t : Cpu} {a b : Authority} {left right : List Event}
    (same : SamePublic s t) (h : Entry s a) (k : Entry t b)
    (hs : ScopedAuthority (scope s) a) (ht : ScopedAuthority (scope t) b)
    (one : AffineTrace s a left) (two : AffineTrace t b right) : left = right := by
  obtain ⟨u, x, c, p, seenL, l, rfl⟩ := one
  obtain ⟨v, y, d, q, seenR, r, rfl⟩ := two
  have rips : u.rip = v.rip := by rw [p.pc, q.pc, same.pc]
  have ldispatch := dispatch_effect p.pc p.live (h.near 0xc1 (by decide))
  have rdispatch := dispatch_effect q.pc q.live (k.near 0xc1 (by decide))
  have ends : (execute dispatch u).rip = (execute dispatch v).rip := by
    rw [ldispatch.pc, rdispatch.pc, l, r, same.pc]
  have stackEquality : (execute dispatch u).regs.get .rsp = (execute dispatch v).regs.get .rsp := by
    rw [ldispatch.regs, rdispatch.regs, p.stack, q.stack, same.sp]
  have lp := h.affine_pointers p l
  have rp := k.affine_pointers q r
  have child : Secp256k1PointAffine.X86_64.PublicInputs (affineEntry u) (affineEntry v) := by
    constructor
    · rw [lp.pc, rp.pc, same.pc]
    · rw [lp.stack, rp.stack, same.sp]
    · rw [lp.xy, rp.xy, same.sp]
    · rw [lp.point, rp.point, same.sp]
    · rw [h.affine_link lp, k.affine_link rp, same.pc]
  rw [same.lift_trace h k hs ht p q seenL seenR, dispatch_public rips p.live q.live,
    affine_prefix_public ends stackEquality ldispatch.live rdispatch.live, native_trace_public c d child]

theorem SamePublic.accept_trace {s t : Cpu} {a b : Authority} {left right : List Event}
    {p : Secp256k1LiftX.ProjectivePoint} (same : SamePublic s t) (h : Entry s a) (k : Entry t b)
    (hs : ScopedAuthority (scope s) a) (ht : ScopedAuthority (scope t) b)
    (one : AcceptedTrace s a p left) (two : AcceptedTrace t b p right) : left = right := by
  obtain ⟨u, x, p, l, rfl⟩ := one
  obtain ⟨v, y, q, r, rfl⟩ := two
  have rips : u.rip = v.rip := by rw [p.pc, q.pc, same.pc]
  have sp : u.regs.get .rsp = v.regs.get .rsp := by rw [p.sp, q.sp, same.sp]
  have dst : u.regs.get .rbp = v.regs.get .rbp := by rw [p.target, q.target, same.output]
  have left := publish_effect u p.live
  have right := publish_effect v q.live
  rw [same.affine_trace h k hs ht l r, publish_public rips sp dst p.live q.live,
    leave_public (left.pc.trans ((congrArg (· + 137#64) rips).trans right.pc.symm))
      (left.sp.trans (sp.trans right.sp.symm)) left.live right.live]

theorem SamePublic.scheduled {s t : Cpu} {a b : Authority}
    (same : SamePublic s t) (h : Entry s a) (k : Entry t b)
    (hs : ScopedAuthority (scope s) a) (ht : ScopedAuthority (scope t) b)
    (envA : Environment (scope s)) (envB : Environment (scope t)) :
    ∃ events outA outB, LinkedSchedule (family s.rip) a envA 0 s events outA ∧
      LinkedSchedule (family t.rip) b envB 0 t events outB ∧ outA.rip = returnPC s ∧ outB.rip = returnPC t ∧
      (∀ e ∈ events, e.1 ≠ returnPC s) ∧ (∀ e ∈ events, e.1 ≠ returnPC t) := by
  have accepted : liftX (inputTag s) (inputX s) = liftX (inputTag t) (inputX t) := by
    rw [same.tag, same.coordinate]
  have paths : ∃ events outA outB, LinkedReplay (family s.rip) a s events outA ∧
      LinkedReplay (family t.rip) b t events outB ∧ outA.rip = returnPC s ∧ outB.rip = returnPC t := by
    cases mode : liftX (inputTag s) (inputX s) with
    | none =>
      obtain ⟨u, x, p, finalS, _, l⟩ := h.reject hs mode
      obtain ⟨v, y, q, finalT, _, r⟩ := k.reject ht (accepted.symm.trans mode)
      rw [← same.reject_trace h k hs ht l r] at q
      exact ⟨x, u, v, p, q, finalS.pc, finalT.pc⟩
    | some pt =>
      obtain ⟨u, x, p, finalS, _, l⟩ := h.accept hs mode
      obtain ⟨v, y, q, finalT, _, r⟩ := k.accept ht (accepted.symm.trans mode)
      rw [← same.accept_trace h k hs ht l r] at q
      exact ⟨x, u, v, p, q, finalS.pc, finalT.pc⟩
  obtain ⟨events, u, v, p, q, retA, retB⟩ := paths
  obtain ⟨m, runA, _⟩ := p.scheduled envA hs h.code_within 0 s.mem (KeepsBorrowed.refl _ _)
  obtain ⟨n, runB, _⟩ := q.scheduled envB ht k.code_within 0 t.mem (KeepsBorrowed.refl _ _)
  exact ⟨events, {u with mem := m}, {v with mem := n}, runA, runB, retA, retB, h.before_return p, k.before_return q⟩

end Discv5.Imported.Secp256k1Decompress.X86_64
