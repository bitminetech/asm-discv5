import ImportedProofs.Secp256k1Verify.X86_64.Serial
import ImportedProofs.Secp256k1Verify.X86_64.WrapperPublic

namespace Discv5.Imported.Secp256k1Verify.X86_64

open X86
open Crypto.Baseline (Authority KeepsBorrowed)
open Crypto.HMACSHA256.X86_64 (ScopedAuthority)
open Crypto.ChaCha20.X86_64 (execute)
open Crypto.P256.PointLoad.X86_64 (parentTrace)
open Crypto.X86_64 (Environment Event)
open Crypto.X86_64.Linked (LinkedSchedule LinkedReplay)
open Secp256k1LiftX (liftX)
open Secp256k1LiftX.X86_64 (PublicInputs returnPC schedule_prefix)

private theorem SamePublic.lift {s t : Cpu} {a b : Authority} (same : SamePublic s t)
    (h : Entry s a) (k : Entry t b) (hs : ScopedAuthority (scope s) a) (ht : ScopedAuthority (scope t) b) :
    PublicInputs (liftState s) (liftState t) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, BitVec.eq_of_toNat_eq ?_, ?_⟩
  · rw [h.lift_args.target, k.lift_args.target, same.pc]
  · rw [h.lift_args.stack, k.lift_args.stack, same.sp]
  · rw [h.lift_args.work, k.lift_args.work, same.sp]
  · rw [h.lift_args.input, k.lift_args.input, same.key]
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
  have ldispatch := dispatch_effect p.pc p.live (h.near 0x45b (by decide))
  have rdispatch := dispatch_effect q.pc q.live (k.near 0x45b (by decide))
  have ends : (execute dispatch u).rip = (execute dispatch v).rip := by
    rw [ldispatch.pc, rdispatch.pc, l, r, same.pc]
  have stackEquality : (execute dispatch u).regs.get .rsp = (execute dispatch v).regs.get .rsp := by
    rw [ldispatch.regs, rdispatch.regs, p.stack, q.stack, same.sp]
  rw [same.lift_trace h k hs ht p q seenL seenR, dispatch_public rips p.live q.live,
    leave_public ends stackEquality ldispatch.live rdispatch.live]

end Discv5.Imported.Secp256k1Verify.X86_64
