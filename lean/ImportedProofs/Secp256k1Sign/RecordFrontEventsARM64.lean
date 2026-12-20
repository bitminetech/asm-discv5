import ImportedProofs.Secp256k1Sign.RecordOpeningARM64

namespace Discv5.RecordBuild.ARM64
open Arm64 Crypto.ARM64.Imported
open Discv5.Baseline (Address)
open Discv5.Hash.ARM64 (CallWords CallTrace)
open Discv5.Copy.ARM64 (Observation)
open Crypto.Baseline (BorrowScope Authority)
open Crypto.HMACSHA256.ARM64 (ScopedPermissions decodedEvents)
open Discv5.IDSign.ARM64 (Nested Scheduled)
set_option maxRecDepth 44000
set_option maxHeartbeats 4200000
attribute [local irreducible] reference signature wire


def frontSites (l : LinkLayout) (s t u v : State) :=
  (decodedEvents (listArgs .content ++ [branch l Envelope.content.edge]) s,
   decodedEvents (copyArgs ++ [branch l Envelope.content.bodyEdge]) t,
   decodedEvents (digestArgs ++ [branch l .digest]) u,
   decodedEvents (signArgs ++ [branch l .sign]) v)

theorem Front.sites_public {l link scope scope' a b fp fp' i j x sk sk' s t u v e c s' t' u' v' e' d}
    (one : Front l link scope a fp i x sk s t u v e c)
    (two : Front l link scope' b fp' j x sk' s' t' u' v' e' d)
    (same : Public i j x sk sk') : frontSites l s t u v = frontSites l s' t' u' v' := by
  have left := one.contentRun
  have right := two.contentRun
  have pc : u.pc = i.pc + 0x90 := by rw [left.body.pc,left.body.start,BitVec.add_assoc];rfl
  have pc' : u'.pc = j.pc + 0x90 := by rw [right.body.pc,right.body.start,BitVec.add_assoc];rfl
  rw [frontSites,frontSites,list_events l left.header.start,list_events l right.header.start,
    body_events l left.body.start,body_events l right.body.start,digest_events l pc,digest_events l pc',
    sign_events l one.digestRun.pc,sign_events l two.digestRun.pc,
    left.header.start,right.header.start,left.header.top,right.header.top,left.body.start,right.body.start,
    left.body.top,right.body.top,left.body.stack,right.body.stack,pc,pc',one.digestRun.pc,two.digestRun.pc,
    one.digestRun.stack,two.digestRun.stack,same.base,same.work]

end Discv5.RecordBuild.ARM64
