import ImportedProofs.Secp256k1Sign.WhoEncoderPublic
import ImportedProofs.Secp256k1Sign.WhoMessagePairRISCV64
import ImportedProofs.Secp256k1Sign.WhoSealedRISCV64

import ImportedProofs.Secp256k1Sign.WhoStoredRISCV64

namespace Discv5.OnWhoareyou.RISCV64

open LeanRV64D Crypto.RISCV64 Crypto.RISCV64.SailPort
open Discv5.Reseed.RISCV64 (TranslatedMemory VirtualState SamePermission)
open Discv5.Bucket.RISCV64 (Placement)
open Discv5.RecordChange.RISCV64 (projection)
open Discv5.RecordBuild.RISCV64 (wrapperObservations)

set_option maxRecDepth 54000
set_option maxHeartbeats 4400000

variable {layout : TranslatedMemory} {ordinary : Addr → Prop} {r : Runtime layout ordinary}
    {p : Placement} {m n z : RegisterMachine} {s t : CPU} {i k : Input}
    {xs : List RequestFind.RISCV64.Access}


open Discv5.PacketEncode.RISCV64 (translation)
open Discv5.RecordChange.RISCV64 (projection)

variable {j : Nat} {side : Party} {u : CPU} {pt qt : Vector UInt8 33}
    {a b : PartySpace} {ev : List Copy.RISCV64.Access}
    {other : TranslatedMemory} {memory} {d : Runtime other memory}
    {m' n' z' : RegisterMachine}

open Discv5.SendMessage (Within)

open Crypto.ARM64.Imported (caller_region_contains_offset)
open Discv5.RecordChange.RISCV64 (Projected)
open Discv5.Reseed.RISCV64 (projectedCPU projectedMemory)
open Discv5.PacketEncode.RISCV64 (ramView)
open EthLibIdentity.Networking.Discv5 (SessionKeys)

attribute [local irreducible] publicKey ephemeral DeriveKeys.reference IDSign.reference
variable {keys keys' : SessionKeys} {sig sig' : ByteArray} {v : CPU} {w w' : RegisterMachine}

open Discv5.RequestMessage.RISCV64 (Entry Completed stack nested inRegion owned)
open Discv5.RecordChange.RISCV64 (project)
open private reg_eq from ImportedProofs.Secp256k1Sign.WhoPartiesRISCV64

variable {q : Placement} {tr : List RequestMessage.RISCV64.Access}


structure AtEncoder (r : Runtime layout ordinary) (i : Input) (j : Nat)
    (pt : Vector UInt8 33) (keys : SessionKeys) (sig : ByteArray)
    (s : CPU) (m n : RegisterMachine) : Prop where
  start : AfterMessage r i j pt keys sig s m
  issued : Invoked r 124 .encode .encode s m n
  kept : Intact r.initial i (encoderEntry r.link r.initial s)

theorem AfterMessage.issue (h : AfterMessage r i j pt keys sig s m)
    (free : ∀ b < 104, ¬held i (frameSP r.initial + BitVec.ofNat 64 b))
    (access : ∀ a ∈ Segment.encode.operands s, a.permitted s.mem = true) :
    ∃ n, AtEncoder r i j pt keys sig s m n := by
  obtain ⟨pos,_,mem⟩ := h.active.encode h.pc r.link
  obtain ⟨z,path,next⟩ := h.live.block 124 .encode h.pc access
  obtain ⟨n,branch,run⟩ := next.call 141 .encode pos
  refine ⟨n,h,⟨rfl,h.pc,⟨z,path,branch⟩,run⟩,h.kept.local_write free ?_⟩
  intro q off
  rw [encoderEntry,mem]
  exact Crypto.ARM64.Imported.read8_of_cell q (output_frame (m := s.mem) h.kept.valid off)

theorem AtEncoder.events (x : AtEncoder r i j pt keys sig s m n)
    (y : AtEncoder d k j qt keys' sig' t m' n')
    (common : Common r d) (pub : SearchPublic i k) :
    invokeEvents r .encode s = invokeEvents d .encode t := by
  have pc : s.pc = t.pc := by rw [x.issued.site,y.issued.site,common.pc]
  have eq := Segment.public .encode d.link pc
    (x.start.active.work.trans (pub.context.trans y.start.active.work.symm))
  change wrapperObservations s (block d.link (.args .encode)) =
    wrapperObservations t (block d.link (.args .encode)) at eq
  rw [invokeEvents,invokeEvents,common.link,common.pc,eq]

end Discv5.OnWhoareyou.RISCV64
