import ImportedProofs.Secp256k1Sign.WhoDecisionRISCV64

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

open Discv5.PacketEncode.RISCV64 (seqPlacement)
open Discv5.SendMessage.RISCV64 (PrefixEffect)
variable {q : Placement} {area : DrawSpace} {link : Hash.RISCV64.LinkedImage}

theorem run_compare (v : CPU) : applyArgs Segment.attach.ops v = checkRecord v := by
  simp only [applyArgs,Segment.ops,List.foldl_append,List.foldl_cons,List.foldl_nil,checkRecord]

theorem AtSequence.compare (h : AtSequence r.initial i j pt keys sig s) (live : Running r m s)
    (free : ∀ b < 104, ¬held i (frameSP r.initial + BitVec.ofNat 64 b))
    (access : ∀ a ∈ Segment.attach.operands s, a.permitted s.mem = true) :
    ∃ n, r.localRun 107 m s .attach n ∧ Running r n (checkRecord s) ∧
      RecordChoice r.initial i j pt keys sig (checkRecord s) := by
  obtain ⟨n,path,next⟩ := live.block 107 .attach h.pc access
  rw [run_compare] at next
  exact ⟨n,path,next,h.decide_record free⟩

theorem AtSequence.events (x : AtSequence r.initial i j pt keys sig s)
    (y : AtSequence d.initial k j qt keys' sig' t)
    (same : Common r d) (pub : SearchPublic i k) :
    wrapperObservations s (block r.link (.test .attach)) =
    wrapperObservations t (block d.link (.test .attach)) := by
  have pc := x.pc.trans ((congrArg (· + 336) same.pc).trans y.pc.symm)
  have header : i.layout.header.base = k.layout.header.base := congrArg (· + 1200) pub.context
  rw [same.link]
  exact Segment.public .attach d.link pc
    ⟨x.active.header.trans (header.trans y.active.header.symm),
      x.active.work.trans (pub.context.trans y.active.work.symm),
      x.active.state.trans (pub.state.trans y.active.state.symm)⟩

end Discv5.OnWhoareyou.RISCV64
