import ImportedProofs.Discv5ENRDecode.ARM64CheckRun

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

open Crypto.Secp256k1.Verify (fieldKind field_kind)
attribute [local irreducible] initialKey request framed tested expected entrance runDecoded decodedEvents liftStart

theorem include_path {α : Type} {code : α → Program}
    (run : LinkedExecution code s es t)
    (embed : α → Discv5.IDVerify.Supplier.ARM64.Image)
    (same : ∀ r, images b (embed r) = code r) :
    LinkedExecution (images b) s es t := by
  induction run with
  | nil _ live => exact .nil _ live
  | @step x y op routine rest allowed running site fetched _ ih =>
    exact .step (routine := embed routine) allowed running
      (by rw [same]; exact site) (by rw [same]; exact fetched) ih

theorem parent (p : LinkedExecution (program b) s es t) :
    LinkedExecution (images b) s es t :=
  include_path p (fun _ => .wrapper) (fun _ => rfl)

theorem field_path {j f} (path : ScalarPath b j s f es t) :
    LinkedExecution (images b) s es t := by
  cases path with
  | @leaf j s v k f =>
    have permit : (PointAdd.ARM64.fieldCode (fieldKind j)).all Crypto.Poly1305.ARM64.localInstruction = true := by
      rcases field_kind j with add|mul
      · rw [add]; decide +kernel
      · rw [mul]; decide +kernel
    have child := Crypto.ARM64.Linked.replay_linked
      (imageAt := fun _ : Unit => leafImage b j) (routine := ()) f.child permit
    exact (parent f.launch).append (include_path child (fun _ => .scalar j) (fun _ => rfl))
  | power f => exact (parent f.launch).append (include_path f.child .inverse (fun _ => rfl))

theorem fields_path {js f} (path : ScalarRun b js s f es t) (live : t.status = .Running) :
    LinkedExecution (images b) s es t := by
  induction path with
  | done => exact .nil _ live
  | next p _ ih => exact (field_path p).append (ih live)

theorem points_path {j k q} (path : PointPath b s j k q es t) :
    LinkedExecution (images b) s es t := by
  cases path with
  | run p l m n =>
    exact ((((parent p.launch).append (include_path p.child .product (fun _ => rfl))).append
      ((parent l.launch).append (include_path l.child .product (fun _ => rfl)))).append
      ((parent m.launch).append (include_path m.child (fun r => .product (.add r)) (fun _ => rfl)))).append
      ((parent n.launch).append (include_path n.child .inverse (fun _ => rfl)))

theorem calculate_path {r k e q} (path : Calculation b s r k e q es t) :
    LinkedExecution (images b) s es t := by
  cases path with
  | run f g _ =>
    have p := points_path g
    exact (fields_path f p.first_running).append p

theorem decision_path {d key} (path : Decision b s d key es t) (live : t.status = .Running) :
    LinkedExecution (images b) s es t := by
  cases path with
  | invalid _ => exact .nil _ live
  | valid _ h =>
    cases h with
    | rejected w _ => exact parent w.path
    | full w m =>
      cases m with
      | done calls c _ =>
        exact (parent w.path).append ((calculate_path calls).append (parent c.replay))

theorem linked_path (path : VerifyPath b s es t) : LinkedExecution (images b) s es t := by
  cases path with
  | done h p l =>
    have ready := ((h.cross p).ready l).1
    have w := parent ready.run.1
    exact ((((parent h.toLaunch.replay).append (include_path p.run .lift (fun _ => rfl))).append
      (parent (h.keyStart p).replay)).append (decision_path l w.first_running)).append w

end Discv5.ENRDecode.ARM64.Check
