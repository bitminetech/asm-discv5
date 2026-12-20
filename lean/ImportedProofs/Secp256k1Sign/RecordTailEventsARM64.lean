import ImportedProofs.Secp256k1Sign.RecordFrontEventsARM64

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


def tailSites (l : LinkLayout) (s t u v : State) :=
  (decodedEvents (listArgs .record ++ [branch l Envelope.record.edge]) s,
   decodedEvents (signatureArgs ++ [branch l .signature]) t,
   decodedEvents (copyArgs ++ [branch l Envelope.record.bodyEdge]) u,
   decodedEvents recordGuard v)

variable {state work base : Address} {l : LinkLayout} {x : Input} {sk : Vector UInt8 32}
  {m : Arm64.Memory} {sig : ByteArray}

open Arm64 Crypto.ARM64.Imported
open Discv5.Copy.ARM64 (Observation)
variable {s t u : State} {xs : List RLPHeader.ARM64.Access}
    {ys : List RLPBytes.ARM64.Access} {events : List Observation}

variable {v : State}

theorem Produced.sites_public {m' sk' sig' s' t' u' v' xs' ys' events'}
    (one : Produced l base state work x sk m sig s t u v xs ys events)
    (two : Produced l base state work x sk' m' sig' s' t' u' v' xs' ys' events')
    (release : reference x sk = reference x sk') :
    tailSites l s t u v = tailSites l s' t' u' v' := by
  have pc : t.pc = base + 0xdc := by rw [one.header.pc,one.header.start,BitVec.add_assoc];rfl
  have pc' : t'.pc = base + 0xdc := by rw [two.header.pc,two.header.start,BitVec.add_assoc];rfl
  obtain ⟨ip,_,_,sp,_⟩ := record_guard (n := (wire x sig).length) one.pc
    (by have := one.candidate.extent;omega) (by rw [one.stack,one.cursor])
  obtain ⟨ip',_,_,sp',_⟩ := record_guard (n := (wire x sig').length) two.pc
    (by have := two.candidate.extent;omega) (by rw [two.stack,two.cursor])
  have size := (one.public two release).2.2.2.1
  rw [tailSites,tailSites,list_events l one.header.start,list_events l two.header.start,
    signature_events l pc,signature_events l pc',body_events l one.copy.start,body_events l two.copy.start,
    record_events,record_events,ip,ip',sp,sp',size,pc,pc',
    one.header.start,two.header.start,one.header.top,two.header.top,one.header.stack,two.header.stack,
    one.copy.start,two.copy.start,one.copy.top,two.copy.top,one.pc,two.pc,one.stack,two.stack]

end Discv5.RecordBuild.ARM64
