import ImportedProofs.Discv5OnHandshake.RISCV64Tag

namespace Discv5.OnHandshake.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM Discv5.RISCV64.LinkedFetch
open Discv5.LogDistance.RISCV64 (Machine Site Encoding link)
open Discv5.Bucket.RISCV64 (Placement view stack stackPointer savedGpr Stable Access observe Frame)
open Discv5.NodeAdd.RISCV64 (Kept volatile branchState)
open Discv5.SetEndpoint.RISCV64 (decodeGPR branchTaken)
open Discv5.Bucket.RISCV64 (advanceData)

set_option maxRecDepth 38000
set_option maxHeartbeats 2000000

open SendMessage (Layout)
open OnMessagePacket (Intact resumeSP PacketData)

open OnMessagePacket (marker challengeSlot)

open RequestDispatch (Chain)
open EthLibIdentity.Networking.Discv5 (SessionKeys)
open Discv5.Hash.RISCV64 (LinkedImage)
open Discv5.Reseed.RISCV64 (TranslatedMemory)
open Crypto.RISCV64 (CPU)

open PacketEncode.RISCV64 (ramView)
open OnMessagePacket.RISCV64 (Projection)

variable {p : Placement} {linked : LinkedImage} {l : Layout} {code : Word → Prop} {d : SendMessage.Input}
  {b : HandleMessage.Directory} {initial s t u : Machine} {i : Input} {c : Driver p linked l code d b initial}


variable {q : Pointers} {j : Nat} {src : Source} {k : SessionKeys}
  {a : Arm64.Memory}

theorem complete_decrypt (env : Boundary c i)
    (x : Progress c i (.child .openMessage :: (.native (plan (MessageDecrypt.RISCV64.handshakeAddress linked) l initial).opened ::
      match (attempt i k).2 with | some _ => (plan (MessageDecrypt.RISCV64.handshakeAddress linked) l initial).install j src | none => (plan (MessageDecrypt.RISCV64.handshakeAddress linked) l initial).exit)) s)
    (call : AtChild (MessageDecrypt.RISCV64.handshakeAddress linked) l q .openMessage s)
    (work : q.work = l.scratch.base) (slot : q.slot = (challengeSlot l j).base)
    (flag : q.flag = sourceFlag src)
    (prior : Pending l i (ramView p initial) (ramView p s))
    (signed : Signed l d i j c.offset src (ramView p s))
    (key : DeriveKeys.reference (derivation i j) = some k)
    (material : KeyBytes l i k a) (setup : Intact l a (ramView p s))
    (cipher : Encrypted l i c.offset k (ramView p s)) :
    Done c i (.child .openMessage :: (.native (plan (MessageDecrypt.RISCV64.handshakeAddress linked) l initial).opened ::
      match (attempt i k).2 with | some _ => (plan (MessageDecrypt.RISCV64.handshakeAddress linked) l initial).install j src | none => (plan (MessageDecrypt.RISCV64.handshakeAddress linked) l initial).exit)) s (Result c i) := by
  have uses : UsesKey i k := ⟨j,signed.found,key⟩
  obtain ⟨t,value,seg,back,fixed,frame,actual,answer⟩ :=
    run_decrypt env x.visit call work uses cipher
  have y := Progress.advance (more := (.native (plan (MessageDecrypt.RISCV64.handshakeAddress linked) l initial).opened ::
      match (attempt i k).2 with | some _ => (plan (MessageDecrypt.RISCV64.handshakeAddress linked) l initial).install j src | none => (plan (MessageDecrypt.RISCV64.handshakeAddress linked) l initial).exit))
    x seg (open_areas frame env.valid).2.2 fixed
  have pc := back.position
  have done := complete_tag (s := s) env y pc work slot flag prior signed key material setup frame actual answer
  exact Block.prepend seg done

end Discv5.OnHandshake.RISCV64
