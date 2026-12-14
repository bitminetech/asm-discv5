import ImportedProofs.Discv5ENRDecode.X86VerifyInvoke
import ImportedProofs.Discv5ENRDecode.X86VerifyFetch
import ImportedProofs.Secp256k1Decompress.X86_64.Public
import ImportedProofs.Secp256k1Verify.X86_64.PublicAccepted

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


open Crypto.X86_64 (Event)

variable {p : Val} {a b : Authority} {s t u v x : Cpu} {one two : List Event}

set_option maxHeartbeats 4000000
set_option maxRecDepth 30000

theorem PointRun.replace (run : PointRun p a s t one) (pc : s.rip = p)
    (path : LinkedReplay (pointFamily s.rip) a s two u) (stop : u.rip = returnPC s) :
    PointRun p a s t two := by
  subst p
  have first := run.entry.before_return path
  obtain ⟨length, rfl⟩ := replay_endpoint (point_fetch s.rip) run.entry.executable run.entry.code
    run.path path run.result.pc stop run.first first
  exact ⟨path, run.entry, run.rights, run.result, length ▸ run.bound, first, replay_access run.rights path⟩

theorem PointRun.pair (l : PointRun p a s t one) (r : PointRun p b u v two) (pc : s.rip = p)
    (same : Discv5.Imported.Secp256k1Decompress.X86_64.SamePublic s u) :
    ∃ events, PointRun p a s t events ∧ PointRun p b u v events := by
  obtain ⟨ops, _, _, left, right, x, y, _⟩ :=
    same.scheduled l.entry r.entry l.rights r.rights (noPeer _) (noPeer _)
  exact ⟨ops, l.replace pc (noPeer_replay left) x, r.replace (same.pc.symm.trans pc) (noPeer_replay right) y⟩

open Discv5.Imported.Secp256k1Verify.X86_64 (fullFamily)

theorem VerifyRun.replace (run : VerifyRun p a s t one) (pc : s.rip = p)
    (path : LinkedReplay (fullFamily s.rip) a s two u) (stop : u.rip = returnPC s) :
    VerifyRun p a s t two := by
  subst p
  have first := run.entry.before_return path
  have code : ∀ r, Crypto.X86_64.Linked.CodeAuthority ((fullFamily s.rip).bytes r)
      ((fullFamily s.rip).address r) a := by
    intro r
    cases r with
    | flags => exact run.entry.executable .verify
    | basic part => exact run.entry.executable part
  have images : ∀ r, loaded ((fullFamily s.rip).bytes r) ((fullFamily s.rip).address r) s := by
    intro r
    cases r with
    | flags => exact run.entry.code .verify
    | basic part => exact run.entry.code part
  obtain ⟨length, rfl⟩ := replay_endpoint (verify_fetch s.rip) code images run.path path
    run.result.pc stop run.first first
  exact ⟨path, run.entry, run.rights, run.curve, run.field, run.aligned, run.result,
    length ▸ run.bound, first, replay_access run.rights path⟩

theorem VerifyRun.pair (l : VerifyRun p a s t one) (r : VerifyRun p b u v two) (pc : s.rip = p)
    (same : Discv5.Imported.Secp256k1Verify.X86_64.SamePublic s u) :
    ∃ events, VerifyRun p a s t events ∧ VerifyRun p b u v events := by
  obtain ⟨ops, _, _, left, right, x, y⟩ :=
    same.serial l.entry r.entry l.rights r.rights l.curve r.curve l.field r.field l.aligned r.aligned
  exact ⟨ops, l.replace pc left x, r.replace (same.pc.symm.trans pc) right y⟩

end Discv5.ENRDecode.X86_64
