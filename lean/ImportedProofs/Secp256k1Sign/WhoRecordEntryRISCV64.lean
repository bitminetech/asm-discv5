import ImportedProofs.Secp256k1Sign.WhoMarkRISCV64
import ImportedProofs.Secp256k1Sign.WhoMarkFrame
import ImportedProofs.Secp256k1Sign.WhoPlainRISCV64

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


structure RecordStart (r : Runtime layout ordinary) (i : Input) (j : Nat)
    (pt : Vector UInt8 33) (keys : SessionKeys) (sig : ByteArray)
    (s : CPU) (m n : RegisterMachine) : Prop where
  choice : RecordChoice r.initial i j pt keys sig s
  yes : older i = true
  input : i.Valid
  issued : Invoked r 116 .copyRecord .copyRecord s m n
  call : RecordCopy r.link r.initial i j (invoke r .copyRecord .copyRecord s)
  prior : (invoke r .copyRecord .copyRecord s).mem = markedRecord i s.mem
  kept : Intact r.initial i (invoke r .copyRecord .copyRecord s)

theorem RecordChoice.enter (h : RecordChoice r.initial i j pt keys sig s) (live : Running r m s)
    (input : i.Valid) (yes : older i = true)
    (free : ∀ b < 104, ¬held i (frameSP r.initial + BitVec.ofNat 64 b))
    (access : ∀ a ∈ Segment.copyRecord.operands s, a.permitted s.mem = true) :
    ∃ n, RecordStart r i j pt keys sig s m n := by
  have ip := h.older_pc yes
  obtain ⟨pos,call,prior⟩ := h.active.copy_record h.kept.valid input h.data ip r.link
  obtain ⟨z,path,next⟩ := live.block 116 .copyRecord ip access
  obtain ⟨n,branch,run⟩ := next.call 120 .copyRecord pos
  refine ⟨n,h,yes,input,⟨rfl,ip,⟨z,path,branch⟩,run⟩,call,prior,h.kept.local_write free ?_⟩
  intro q off
  change (invoke r .copyRecord .copyRecord s).mem = _ at prior
  rw [prior]
  exact Crypto.ARM64.Imported.read8_of_cell q (marked_frame (m := s.mem) h.kept.valid off)

theorem RecordStart.events (x : RecordStart r i j pt keys sig s m n)
    (y : RecordStart d k j qt keys' sig' t m' n')
    (same : Common r d) (pub : SearchPublic i k) :
    invokeEvents r .copyRecord s = invokeEvents d .copyRecord t := by
  have pc : s.pc = t.pc := by rw [x.issued.site,y.issued.site,same.pc]
  have header : i.layout.header.base = k.layout.header.base := congrArg (· + 1200) pub.context
  have eq := Segment.public .copyRecord d.link pc
    ⟨x.choice.active.state.trans (pub.state.trans y.choice.active.state.symm),
      x.choice.active.header.trans (header.trans y.choice.active.header.symm)⟩
  change wrapperObservations s (block d.link (.args .copyRecord)) =
    wrapperObservations t (block d.link (.args .copyRecord)) at eq
  rw [invokeEvents,invokeEvents,same.link,same.pc,eq]

end Discv5.OnWhoareyou.RISCV64
