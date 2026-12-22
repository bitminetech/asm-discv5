import ImportedProofs.Discv5ENRDecode.X86VerifyInvoke
import ImportedProofs.Discv5ENRDecode.X86VerifyFetch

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
  obtain ⟨length, rfl⟩ := replay_endpoint (point_fetch s.rip) run.entry.invocation.access run.entry.invocation.code
    run.path path run.result.pc stop run.first first
  exact ⟨path, run.entry, run.rights, run.result, length ▸ run.bound, first, replay_access run.rights path⟩

theorem PointRun.pair (l : PointRun p a s t one) (r : PointRun p b u v two) (pc : s.rip = p)
    (same : Expand.SamePublic s u) :
    ∃ events, PointRun p a s t events ∧ PointRun p b u v events := by
  obtain ⟨ops,_,_,left,right,x,y⟩ := same.serial l.entry r.entry
  exact ⟨ops, l.replace pc left x, r.replace (same.pc.symm.trans pc) right y⟩

open Discv5.IDVerify.Supplier.X86_64 (fullFamily)

theorem VerifyRun.replace (run : VerifyRun p a s t one) (pc : s.rip = p)
    (path : LinkedReplay (fullFamily s.rip) a s two u) (stop : u.rip = returnPC s) :
    VerifyRun p a s t two := by
  subst p
  have first := run.entry.before_return path
  obtain ⟨length, rfl⟩ := replay_endpoint (verify_fetch s.rip)
    (fun r => ⟨(run.entry.code_authority r).code,run.entry.separate⟩) run.entry.code run.path path
    run.result.pc stop run.first first
  exact ⟨path, run.entry, run.rights, run.result,
    length ▸ run.bound, first, replay_access run.rights path⟩

theorem VerifyRun.pair (l : VerifyRun p a s t one) (r : VerifyRun p b u v two) (pc : s.rip = p)
    (same : Discv5.IDVerify.Supplier.X86_64.SamePublic s u) :
    ∃ events, VerifyRun p a s t events ∧ VerifyRun p b u v events := by
  obtain ⟨ops, _, _, left, right, x, y⟩ :=
    same.serial l.entry r.entry
  exact ⟨ops, l.replace pc left x, r.replace (same.pc.symm.trans pc) right y⟩

end Discv5.ENRDecode.X86_64
