import ImportedProofs.Secp256k1PointAffine.RISCV64.Rights

namespace Discv5.Imported.Secp256k1PointAffine.RISCV64

open Crypto.RISCV64 (CPU Addr Access)
open Crypto.RISCV64.Linked (Images Replay)
open Crypto.X25519.Invert.RISCV64 (Op)
open Crypto.Keccak256 (fetchBytes)

theorem OctetAgreement.fetch {Label : Type} {images : Images Label} {s t : CPU}
    (same : OctetAgreement s t) (label : Label) : images.fetch label s = images.fetch label t := by
  unfold Images.fetch
  rw [← same.pc]
  let off := (s.pc - images.address label).toNat
  change (images.decode label off).bind _ = (images.decode label off).bind _
  cases atSite : images.decode label off with
  | none => rfl
  | some op =>
    simp only [Option.bind_some, fetchBytes]
    apply congrArg (images.decoder label)
    apply congrArg List.toArray
    apply List.map_congr_left
    intro j _
    exact congrArg UInt8.ofBitVec (same.memory _)

theorem replay_transport {Label : Type} {images : Images Label} {thin out live : CPU}
    {events : List (List Access)} (path : Replay images thin events out)
    (same : OctetAgreement thin live) (rights : RightsLift thin.mem live.mem) :
    ∃ final, Replay images live events final ∧ OctetAgreement out final := by
  induction path generalizing live with
  | nil => exact ⟨live, .nil _, same⟩
  | @step s t label op events fetched grants _ ih =>
    obtain ⟨final, suffix, agreement⟩ := ih (same.step op) (rights.step op)
    have seen := same.accesses op
    have allowed : (op.accesses live).all (Access.permitted live.mem) = true := by
      rw [← seen]
      exact List.all_eq_true.mpr (fun a h => rights.permitted a (List.all_eq_true.mp grants a h))
    refine ⟨final, ?_, agreement⟩
    rw [seen]
    exact .step ((same.fetch label).symm.trans fetched) allowed suffix

end Discv5.Imported.Secp256k1PointAffine.RISCV64
