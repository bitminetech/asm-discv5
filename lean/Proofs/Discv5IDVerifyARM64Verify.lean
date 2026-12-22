import Proofs.Discv5IDVerifyARM64VerifySetup

namespace Discv5.IDVerify.ARM64

open Arm64 Crypto.ARM64.Imported
open Crypto.Baseline (CallAccess)
open Discv5.IDVerify.Supplier.ARM64 (Serial serial_pair prepared_site caller_borrow)

variable {layout : LinkLayout} {s t out : State} {events : List InstructionObservation}

theorem verify_serial (entry : CallerEntry layout s) (linked : VerifyLinked layout s)
    (h : Hashed s t) :
    ∃ events out, Serial (verifyAddress s.pc layout) (inputs s) (verifyChild layout s t) events out := by
  have same : PublicInput s s :=
    ⟨⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩,rfl,rfl,rfl,rfl,rfl⟩
  obtain ⟨x,_,tr,run,_⟩ := serial_pair entry h linked.loader linked.table
    entry h linked.loader linked.table same
  exact ⟨tr,x,run⟩

end Discv5.IDVerify.ARM64
