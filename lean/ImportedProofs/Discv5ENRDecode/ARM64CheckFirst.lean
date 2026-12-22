import ImportedProofs.Discv5ENRDecode.ARM64PointMulRun
import ImportedProofs.Discv5ENRDecode.ARM64AffineTranscript
import Proofs.Discv5IDVerifyARM64SupplierFirst

namespace Discv5.ENRDecode.ARM64.Check

open Arm64
open Crypto.ARM64.Imported (InstructionObservation runDecoded)
open Crypto.ARM64.Linked (LinkedExecution)
open Crypto.Secp256k1 Crypto.Secp256k1.Verify.ARM64
open Discv5.IDVerify.Supplier.ARM64
open Curve (after take_span)
open Crypto.HMACSHA256.ARM64 (decodedEvents decodedEvents_append)

set_option maxRecDepth 24000
set_option maxHeartbeats 4200000

variable {b : BitVec 64} {s t u v : State} {mark : BitVec 64 → Bool}
  {known : BitVec 64 → Prop} {es : List InstructionObservation}

open Discv5.IDVerify.ARM64 (FetchedTrace linked_trace)
open private Discv5.IDVerify.Supplier.ARM64.fetch_inside from Proofs.Discv5IDVerifyARM64SupplierFirst

variable {ι : Type} {prog : ι → Program} {link : BitVec 64}

theorem child_boundary (z : Site b v)
    (cover : ∀ i, covers b (prog i))
    (image : ∀ i, ∃ j, prog i = images b j)
    (path : LinkedExecution prog s es t) (target : link.toNat < b.toNat + 800) :
    ∀ e ∈ es, e.pc ≠ link := by
  induction path with
  | nil => simp
  | @step before _ op r _ _ _ fetch _ _ ih =>
    intro e member
    rcases List.mem_cons.mp member with rfl | later
    · have valid : (⟨(prog r).base,(prog r).code.length⟩ : Crypto.Baseline.Region).Valid := by
        obtain ⟨j,eq⟩ := image r
        rw [eq]
        exact z.text_extent j
      have h := (cover r _ (Discv5.IDVerify.Supplier.ARM64.fetch_inside valid fetch)).2
      change before.pc ≠ link
      intro eq
      rw [eq] at h
      exact (Nat.not_lt.mpr h) target
    · exact ih e later

theorem child_unique (z : Site b v)
    (cover : ∀ i, covers b (prog i))
    (image : ∀ i, ∃ j, prog i = images b j)
    (target : link.toNat < b.toNat + 800) {tr}
    (a : LinkedExecution prog s es t) (pc : t.pc = link)
    (d : LinkedExecution prog s tr u) (ret : u.pc = link) : es = tr :=
  (FetchedTrace.firstReturn_trace_unique (layout := .unixRunner) (base := 0)
    (linked_trace a) pc (child_boundary z cover image a target)
    (linked_trace d) ret (child_boundary z cover image d target)).1

theorem small {off : Nat} (h : off < 800) (eq : link = b + BitVec.ofNat 64 off) :
    link.toNat < b.toNat + 800 := by
  rw [eq,BitVec.toNat_add,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (show off < 2^64 by omega)]
  omega

end Discv5.ENRDecode.ARM64.Check
