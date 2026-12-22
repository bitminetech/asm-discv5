import ImportedProofs.Secp256k1Sign.WhoTakenRISCV64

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

variable {area : DrawSpace} {link : Hash.RISCV64.LinkedImage} {tr : List Access}
structure SenderRights (r : Runtime layout ordinary) (p : Placement) (a : PartySpace)
    (i : Input) (n : RegisterMachine) : Prop where
  map : translation p a.seen a.owned = layout
  ram : p.ordinary = ordinary
  grant : Copy.RISCV64.Entry (MsgFinish.RISCV64.layout p) (target r.link r.initial.pc .copyId) n
  visible : ∀ x, held i x → a.seen x
  unique : ∀ x, held i x → ∀ y, i.layout.outgoingId.Contains y → p.physical x = p.physical y → x = y
  clear : CopyClear p r.initial i i.layout.outgoingId

structure SenderStart (r : Runtime layout ordinary) (p : Placement) (i : Input) (j : Nat)
    (pt : Vector UInt8 33) (keys : SessionKeys) (sig : ByteArray)
    (s : CPU) (m n : RegisterMachine) : Prop where
  issued : Invoked r 95 .copyId .copyId s m n
  call : SenderCopy r.link r.initial i j (invoke r .copyId .copyId s)
  kept : Intact r.initial i (invoke r .copyId .copyId s)
  input : i.Valid
  prior : ∀ q, held i q → (invoke r .copyId .copyId s).mem.read8 q = (ramView p m).read8 q
  draw : ∃ area link u z tr, DrawGrant p area link i u z ∧ SampleRun .iv p area link i u z m tr ∧
    ReadyIV i pt keys sig (ramView p z)

theorem Taken.sender (h : Taken r p area link i j .iv 296 u m n tr)
    (input : i.Valid) (data : ReadyIV i pt keys sig (ramView p m)) :
    ∃ z, SenderStart r p i j pt keys sig (projection layout n u) n z := by
  obtain ⟨z,issued⟩ := h.live.invoke 95 plain_copy_id h.pc
  obtain ⟨_,call,_⟩ := h.active.copy_id h.pc r.link
  have keep := plain_copy_id.invoke_mem r (projection layout n u)
  have view := h.start.maps.view (s := u) h.live.mapped.regs
  refine ⟨z,issued,call,h.kept.change keep,input,?_,area,link,u,m,tr,h.start.grant,h.run,data⟩
  intro q hit
  rw [keep]
  exact (view.ram q (h.start.grant.visible q hit)).symm

theorem IVStart.ready (h : IVStart r i j keys s t m n)
    (input : i.Valid) (offer : Offer i j pt keys sig s.mem)
    (free : ∀ b < 104, ¬held i (frameSP r.initial + BitVec.ofNat 64 b))
    (space : RandomSpace r area) (maps : DrawMapping layout p area)
    (grant : DrawGrant p area link i (sampleEntry r.link r.initial t .iv) n) :
    SampleStart r p area link i j .iv 296 (sampleEntry r.link r.initial t .iv) n ∧
    ReadyIV i pt keys sig (ramView p n) := by
  have k := h.put
  obtain ⟨_,data⟩ := k.active.start_iv k.pc k.selected k.kept.valid input offer k.stored grant
  exact ⟨⟨h.issued.running,h.call,h.kept,free,space,maps,grant,data.state.generator⟩,data⟩

end Discv5.OnWhoareyou.RISCV64
