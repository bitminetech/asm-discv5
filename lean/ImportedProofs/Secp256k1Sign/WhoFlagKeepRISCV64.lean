import ImportedProofs.Secp256k1Sign.WhoPutPairRISCV64
import ImportedProofs.Secp256k1Sign.WhoFlowRISCV64
import ImportedProofs.Secp256k1Sign.WhoFlagFrame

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


variable {v : CPU}
variable {keys keys' : SessionKeys} {sig sig' : ByteArray}
open Crypto.ARM64.Imported (read8_of_cell)

theorem Intact.local_write (h : Intact s i u)
    (free : ∀ b < 104, ¬held i (frameSP s + BitVec.ofNat 64 b))
    (keep : ∀ q, ¬held i q → v.mem.read8 q = u.mem.read8 q) : Intact s i v := by
  refine ⟨h.valid,h.queue.trans ⟨h.valid.actions.1,?_⟩,?_⟩
  · intro q hit
    exact keep q (actions_free h.valid hit)
  · rintro q ⟨b,hb,rfl⟩
    exact (keep _ (free b hb)).trans (h.saved _ ⟨b,hb,rfl⟩)

theorem Intact.flag (h : Intact s i u)
    (free : ∀ b < 104, ¬held i (frameSP s + BitVec.ofNat 64 b))
    (eq : v.mem = flagged i u.mem) : Intact s i v := by
  apply h.local_write free
  intro q off
  rw [eq]
  exact read8_of_cell q (flagged_frame h.valid _ q off)

structure IVStart (r : Runtime layout ordinary) (i : Input) (j : Nat) (keys : SessionKeys)
    (s t : CPU) (m n : RegisterMachine) : Prop where
  put : AfterPut r i j keys s t m
  issued : Invoked r 86 .drawIV .drawIV t m n
  call : SampleCall r.link r.initial i j .iv 296 (sampleEntry r.link r.initial t .iv)
  kept : Intact r.initial i (sampleEntry r.link r.initial t .iv)

theorem AfterPut.iv (h : AfterPut r i j keys s t m)
    (free : ∀ b < 104, ¬held i (frameSP r.initial + BitVec.ofNat 64 b))
    (write : ∀ a ∈ Segment.drawIV.operands t, a.permitted t.mem = true) :
    ∃ n, IVStart r i j keys s t m n := by
  obtain ⟨ip,call,mem⟩ := h.active.iv h.pc h.selected r.link
  obtain ⟨z,path,live⟩ := h.live.block 86 .drawIV h.pc write
  obtain ⟨n,branch,next⟩ := live.call 94 .drawIV ip
  exact ⟨n,h,⟨rfl,h.pc,⟨z,path,branch⟩,next⟩,call,h.kept.flag free mem⟩

theorem AfterPut.iv_events (x : AfterPut r i j keys s u m) (y : AfterPut d k j keys' t v n)
    (same : Common r d) (pub : CachePublic i k) :
    invokeEvents r .drawIV u = invokeEvents d .drawIV v := by
  have pc := x.pc.trans ((congrArg (· + 272) same.pc).trans y.pc.symm)
  have header : i.layout.header.base = k.layout.header.base := congrArg (· + 1200) pub.work
  have equal := Segment.public .drawIV d.link pc
    ⟨x.selected.trans (pub.chosen.trans y.selected.symm),
      x.active.header.trans (header.trans y.active.header.symm)⟩
  simp only [Segment.part] at equal
  rw [invokeEvents,invokeEvents,same.link,same.pc,equal]

end Discv5.OnWhoareyou.RISCV64
