import ImportedProofs.Secp256k1Sign.WhoMessageFrameRISCV64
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

theorem AtMessage.issue (h : AtMessage r.initial i j pt keys sig s) (live : Running r m s)
    (input : i.Valid) (pending : waiting i = some j) :
    ∃ n, Invoked r 121 .message .message s m n ∧
      (MessageRights r p a i n → MessageStart r p a i j pt keys sig (invoke r .message .message s) n) := by
  obtain ⟨n,issued⟩ := live.invoke 121 plain_message h.pc
  obtain ⟨_,call,_⟩ := h.active.message h.pc r.link
  have same := plain_message.invoke_mem r s
  refine ⟨n,issued,fun rights => ⟨issued.running,call,h.kept.change same,?_,input,pending,rights⟩⟩
  rw [same]
  exact h.data

structure AfterMessage (r : Runtime layout ordinary) (i : Input) (j : Nat)
    (pt : Vector UInt8 33) (keys : SessionKeys) (sig : ByteArray) (v : CPU) (n : RegisterMachine) : Prop where
  live : Running r n v
  active : Sending r.initial i j v
  pc : v.pc = r.initial.pc + 398
  kept : Intact r.initial i v
  call : EncodeCall r.link r.initial i j (encoderEntry r.link r.initial v)
  data : PreparedPacket i j pt keys sig (encoderEntry r.link r.initial v).mem

theorem MessageStart.advance (h : MessageStart r p a i j pt keys sig s m)
    (run : Completed (target r.link r.initial.pc .message) m n tr) :
    AfterMessage r i j pt keys sig (projection layout n s) n := by
  have rights := h.rights
  have start := h.view
  have proj := message_projection start rights.entry run
  have stop : VirtualState (translation p a.seen a.owned) n (projection layout n s) := by
    rw [← rights.map]
    exact proj.mapped
  obtain ⟨args,data⟩ := h.args
  obtain ⟨active,ip,_⟩ := h.call.leave args h.kept.valid rights.first rights.second
    start.regs stop.regs rights.unique rights.entry run
  obtain ⟨call,packet⟩ := h.call.to_encoder args h.kept.valid rights.first rights.second
    start.regs stop.regs rights.unique rights.entry run data h.input h.wait stop rights.visible
  rw [rights.map,rights.ram] at proj
  refine ⟨h.live.resume proj ?_,active,ip,⟨h.kept.valid,
    h.kept.queue.trans ⟨h.kept.valid.actions.1,fun x hit => h.frame run x (.inr (.inl hit))⟩,
    fun x hit => (h.frame run x (.inl hit)).trans (h.kept.saved x hit)⟩,call,packet⟩
  intro x exec
  rw [← h.live.permission] at exec
  exact h.frame run x (.inr (.inr exec))

theorem MessageStart.pair (x : MessageStart r p a i j pt keys sig s m)
    (y : MessageStart d p b k j qt keys' sig' t m')
    (common : Common r d) (pub : MessagePublic i k j) :
    ∃ n n' tr, Completed (target r.link r.initial.pc .message) m n tr ∧
      Completed (target d.link d.initial.pc .message) m' n' tr ∧
      AfterMessage r i j pt keys sig (projection layout n s) n ∧
      AfterMessage d k j qt keys' sig' (projection other n' t) n' ∧ tr.length ≤ 9600 := by
  have rhs := y.call
  rw [← common.link] at rhs
  have sp : frameSP r.initial = frameSP d.initial := by rw [frameSP,frameSP,common.stack]
  have same := x.call.same rhs x.args.1 y.args.1 x.input y.input x.wait y.wait common.pc sp pub
    x.view.regs y.view.regs
  have grant := y.rights.entry
  rw [← common.link,← common.pc] at grant
  obtain ⟨n,n',tr,one,two,bound,_⟩ := message_pair x.args.1 y.args.1 x.input y.input
    x.wait y.wait x.rights.entry grant same
  rw [common.pc,common.link] at two
  exact ⟨n,n',tr,one,two,x.advance one,y.advance two,bound⟩

end Discv5.OnWhoareyou.RISCV64
