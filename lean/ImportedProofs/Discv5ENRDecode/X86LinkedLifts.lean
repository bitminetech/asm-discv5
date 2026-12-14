import ImportedProofs.Discv5ENRDecode.X86Interleaved

namespace Discv5.ENRDecode.X86_64

open X86
open Crypto.Baseline (Authority)
open Crypto.ChaCha20.X86_64 (execute)
open Crypto.HMACSHA256.X86_64 (savedBase savedOffset)
open Crypto.Poly1305.X86_64 (CodeAuthority DataPermitted DataGrants)
open Crypto.X86_64 (savedReg)
open Crypto.X86_64.FieldReplay (loaded)
open Crypto.X86_64.Linked (LinkedReplay)
open Crypto.P256.PointLoad.X86_64 (parentTrace)
open Discv5.Imported.Secp256k1LiftX.X86_64 (returnPC Returned)

open Crypto.Baseline (BorrowScope KeepsBorrowed CallAccess DataRace)
open Crypto.X86_64 (Event Environment)
open Crypto.X86_64.Linked (LinkedSchedule)
open Crypto.HMACSHA256.X86_64 (ScopedAuthority)
open Discv5.Imported.Secp256k1Verify.X86_64 (fullFamily)
open Discv5.Hash.X86_64 (allEvents)
open Discv5.IDVerify.X86_64 (CopySchedule)

set_option maxHeartbeats 3000000
set_option maxRecDepth 15000

variable {outer : BorrowScope} {env : Environment outer} {base sha keccak : Val} {layout : LinkLayout}
  {a pointAuth verifyAuth : Authority} {s t u v : Cpu} {left right : List Observation}
  {ops : List Event} {sw kw : UInt32} {extent off n : Nat} {wire : ByteArray}

theorem lift_parent (rights : ScopedAuthority outer a)
    (code : CodeAuthority (chunks layout) base a)
    (path : LinkedReplay (family base layout) a t ops u) (env : Environment outer) :
    Lift env base layout a pointAuth verifyAuth sha keccak t (ops.map Observation.scalar) u := by
  intro tick actual same
  obtain ⟨m, run, kept⟩ := path.scheduled env rights
    (fun _ j h => rights.exec _ (code.code j h).2) tick actual same
  exact ⟨m, .parent run, kept⟩

theorem lift_point (g : ScopedAuthority outer pointAuth)
    (start : t.rip = pointBase base layout)
    (r : PointRun (pointBase base layout) pointAuth t u ops) (env : Environment outer) :
    Lift env base layout a pointAuth verifyAuth sha keccak t (ops.map Observation.scalar) u := by
  intro tick actual same
  have held : ∀ part, ∀ j < Crypto.Keccak256.byteLength ((pointFamily (pointBase base layout)).bytes part),
      outer.protected ((pointFamily (pointBase base layout)).address part + BitVec.ofNat 64 j) := by
    rw [← start]
    exact fun part j fit => g.exec _ ((r.entry.executable part).code j fit).2
  obtain ⟨m, run, kept⟩ := r.path.scheduled env g held tick actual same
  exact ⟨m, .point run, kept⟩

open Discv5.Imported.Secp256k1Verify.X86_64 (image_fits image_address routineOffset linked)
open Crypto.ARM64.Imported (caller_region_contains_offset)

theorem lift_verify (g : ScopedAuthority outer verifyAuth)
    (start : t.rip = verifyBase base layout)
    (r : VerifyRun (verifyBase base layout) verifyAuth t u ops) (env : Environment outer) :
    Lift env base layout a pointAuth verifyAuth sha keccak t (ops.map Observation.scalar) u := by
  intro tick actual same
  have held : ∀ part, ∀ j < Crypto.Keccak256.byteLength ((fullFamily (verifyBase base layout)).bytes part),
      outer.protected ((fullFamily (verifyBase base layout)).address part + BitVec.ofNat 64 j) := by
    rw [← start]
    intro part j fit
    have extent := image_fits t.rip part
    rw [image_address, BitVec.add_assoc, ← BitVec.ofNat_add]
    exact g.read _ (r.entry.image.read _ (caller_region_contains_offset (linked t) r.entry.image.extent
      (routineOffset part + j) (by change _ < 0x1998; omega))).2
  obtain ⟨m, run, kept⟩ := r.path.scheduled env g held tick actual same
  exact ⟨m, .verify run, kept⟩

theorem lift_copy {steps : List Discv5.Copy.X86_64.Observation}
    (grant : ScopedAuthority outer a)
    (entry : Discv5.Copy.X86_64.Entry (copyGrants a) t)
    (run : Discv5.Copy.X86_64.Completed t u steps)
    (access : ∀ op ∈ steps, Discv5.Copy.X86_64.Granted (copyGrants a) t op)
    (env : Environment outer) : Lift env base layout a pointAuth verifyAuth sha keccak t (steps.map Observation.copy) u := by
  intro tick actual same
  obtain ⟨m, path, kept⟩ := copy_schedule grant entry run access env tick actual same
  have ret : Discv5.Copy.X86_64.continuation {t with mem := actual} = Discv5.Copy.X86_64.continuation t :=
    borrowed_word _ _ (fun i hi => same _ (grant.read _ (entry.stackGrant _
      (Discv5.Bucket.X86_64.offset_in entry.stackValid hi))))
  exact ⟨m, .copy (by rw [ret]; exact path), kept⟩

end Discv5.ENRDecode.X86_64
