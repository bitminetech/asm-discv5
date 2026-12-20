import ImportedProofs.Secp256k1Sign.RecordFrontEventsX86_64

namespace Discv5.RecordBuild.X86_64
open X86
open Crypto.Baseline (Authority BorrowScope)
open Discv5.Baseline (Address Region)
open Crypto.X86_64 (byteView read64_write64)
open Crypto.ChaCha20.X86_64 (execute)
open Crypto.HMACSHA256 (stackRegion stackRegion_valid)
set_option maxRecDepth 46000
set_option maxHeartbeats 4200000
open Crypto.HMACSHA256 (regionSlice_inside)
open Crypto.HMACSHA256.X86_64 (ScopedAuthority)
open Crypto.X86_64 (Environment Event)
open Discv5.IDSign.X86_64 (Nested Preserved Scheduled)
open Discv5.IDVerify.X86_64.CallerABI (returnPC)
open Discv5.Copy.X86_64 (Observation)
open Discv5.Hash.X86_64 (allEvents)
open Discv5.IDSign.X86_64 (TextBounds)
open Crypto.P256.PointLoad.X86_64 (parentTrace)
attribute [local irreducible] reference signature wire


def tailSites (l : LinkLayout) (s t u v : Cpu) :=
  (parentTrace (listArgs .record ++ [branch Envelope.record.edge l]) s,
   parentTrace (signatureArgs ++ [branch .signature l]) t,
   parentTrace (bodyArgs ++ [branch Envelope.record.bodyEdge l]) u,
   parentTrace recordGuard v)

variable {state work base : Address} {l : LinkLayout} {x : Input} {sk : Vector UInt8 32}
  {m : Arm64.Memory} {sig : ByteArray}

open X86
open Crypto.X86_64 (byteView)
open Crypto.ChaCha20.X86_64 (execute)
open Discv5.Copy.X86_64 (Grants Observation)
variable {s t u : Cpu} {xs : List RLPHeader.X86_64.Access}
    {ys : List RLPBytes.X86_64.Access} {a : RLPHeader.X86_64.Authority}
    {b : RLPBytes.X86_64.Authority} {g : Grants}

variable {v : Cpu} {events : List Observation}

theorem Produced.sites_public {m' sk' sig' s' t' u' v' xs' ys' events' a' b' g'}
    (one : Produced a b g l base state work x sk m sig s t u v xs ys events)
    (two : Produced a' b' g' l base state work x sk' m' sig' s' t' u' v' xs' ys' events') :
    tailSites l s t u v = tailSites l s' t' u' v' := by
  rw [tailSites,tailSites,list_events _ _ _ one.header.live,list_events _ _ _ two.header.live,
    signature_events _ _ one.header.done.restored.2.2.1,signature_events _ _ two.header.done.restored.2.2.1,
    body_events _ _ _ one.copy.live,body_events _ _ _ two.copy.live,
    record_events _ one.copy.transfer.live,record_events _ two.copy.transfer.live,one.header.pc,two.header.pc,
    one.header.start,two.header.start,one.header.top,two.header.top,one.header.stack,two.header.stack,
    one.copy.start,two.copy.start,one.copy.top,two.copy.top,one.pc,two.pc]

end Discv5.RecordBuild.X86_64
