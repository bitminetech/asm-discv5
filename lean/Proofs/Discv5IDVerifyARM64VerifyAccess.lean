import Proofs.Discv5IDVerifyARM64Verify

namespace Discv5.IDVerify.ARM64

open Arm64 Crypto.ARM64.Imported
open Crypto.Baseline (CallAccess)
open Discv5.IDVerify.Supplier.ARM64 (Serial serial_pair prepared_site caller_borrow)

variable {layout : LinkLayout} {s t out : State} {events : List InstructionObservation}

theorem verifier_access (entry : CallerEntry layout s) (linked : VerifyLinked layout s)
    (h : Hashed s t)
    (run : Serial (verifyAddress s.pc layout) (inputs s) (verifyChild layout s t) events out) :
    ∀ e ∈ events, CallAccess (callScope layout s) (observedAccessEvent e) := by
  have regs := (prepareVerify entry h).2.1
  have loan := caller_borrow entry regs linked.grant.valid
  exact fun e he => loan.access (run.allowed e he)

theorem verifier_public {a b other : State} {es : List InstructionObservation}
    (entry : CallerEntry layout s) (linked : VerifyLinked layout s) (h : Hashed s t)
    (entry' : CallerEntry layout a) (linked' : VerifyLinked layout a) (h' : Hashed a b)
    (same : PublicInput s a)
    (left : Serial (verifyAddress s.pc layout) (inputs s) (verifyChild layout s t) events out)
    (right : Serial (verifyAddress a.pc layout) (inputs a) (verifyChild layout a b) es other) :
    events = es := by
  obtain ⟨_,_,_,p,q⟩ := serial_pair entry h linked.loader linked.table
    entry' h' linked'.loader linked'.table same
  have x := prepared_site entry h linked.loader linked.table.toLiterals
  have y := prepared_site entry' h' linked'.loader linked'.table.toLiterals
  have lx := (prepareVerify entry h).2.1.link
  have ly := (prepareVerify entry' h').2.1.link
  have first := left.unique p x (by rw [lx]; exact linked.continuationOutside)
  have second := right.unique q y (by rw [ly]; exact linked'.continuationOutside)
  exact first.1.trans second.1.symm

end Discv5.IDVerify.ARM64
