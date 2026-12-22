import ImportedProofs.Secp256k1Sign.WhoJourneyPairRISCV64
import ImportedProofs.Secp256k1Sign.WhoReplySafetyRISCV64

namespace Discv5.OnWhoareyou.RISCV64

open LeanRV64D Crypto.RISCV64 Crypto.RISCV64.SailPort
open Discv5.Reseed.RISCV64 (TranslatedMemory)
open Discv5.Bucket.RISCV64 (Placement)
open Discv5.RecordChange.RISCV64 (projection)
open Discv5.RecordBuild.RISCV64 (wrapperObservations)
open Discv5.PacketEncode.RISCV64 (ramView)
open EthLibIdentity.Networking.Discv5 (SessionKeys)

set_option maxRecDepth 54000
set_option maxHeartbeats 5300000
attribute [local irreducible] PacketEncode.reference IDSign.reference publicKey

variable {layout other : TranslatedMemory} {ordinary memory : Addr → Prop}
    {r : Runtime layout ordinary} {d : Runtime other memory} {p : Placement}
    {m n m' n' : RegisterMachine} {s t : CPU} {i k : Input} {j : Fin 32}
    {pt qt : Vector UInt8 33} {keys keys' : SessionKeys} {sig sig' : ByteArray}
    {code : Addr → Prop} {actual : Nat} {bind : Fin 32 → SendMessage.RISCV64.Binding}
    {a b c e : PartySpace}

open Discv5.PacketEncode.RISCV64 (translation)
open Discv5.Reseed.RISCV64 (PeerWrite)

variable {K : HandshakePlan}

open Discv5.Init.RISCV64.KeyCall (Owned)
open Discv5.RISCV64.LinuxRAM (RAMFrame)

def KeyStates.safe (w : KeyStates) (r : Runtime layout ordinary) (K : HandshakePlan)
    (i : Input) (j : Fin 32) : Prop :=
  let d := K.auth.reply.draw
  ∃ m n z y v u, ReadyKey r d.wire.place d.keyArea d.image i j.val m n z y v u w.trace.search w.trace.random ∧
    (∀ e ∈ w.trace.search, RequestFind.RISCV64.Granted d.wire.place m (target r.link r.initial.pc .findRequest) e) ∧
    DrawSafe d.wire.place d.keyArea d.image (scalarEntry r i n) y v ∧
    ∃ port : PointPort r i n v u,
      port.call.machine = u ∧ Owned (port.policy port.call.cpu) w.trace.key

theorem AnswerRun.keySafe {w out} (h : AnswerRun r K i j code w out) :
    w.safe r K i j := by
  rcases w with ⟨tr,result,last⟩
  have checked := h.checked
  change KeyRun r K.auth.reply.draw.wire.place K.auth.reply.draw.keyArea K.auth.reply.draw.image i j.val tr result last at checked
  cases checked with
  | @done m n z y v u xs tr key out last ready port ran verified =>
    have f := ready.before.before.lookup.run
    exact ⟨m,n,z,y,v,u,ready,
      (_root_.RISCV64.discv5_request_find.equal.memorySafety _ _ _ _ _ f.loan.entry f.completed).1,
      (_root_.RISCV64.discv5_random.equal.memorySafety _ _ _ _ _ _ _ _ _ ready.rights.grant.entry ready.draw.draw.1).1,
      port,port.rights.machine,ran.owned⟩

def KdfStates.safe (w : KdfStates) (r : Runtime layout ordinary) (K : HandshakePlan) (i : Input) : Prop :=
  let p := K.auth.reply.draw.wire.place
  CopySafe (MsgFinish.RISCV64.layout p) (target r.link r.initial.pc .copyLocal) w.opened w.first w.localTrace ∧
  CopySafe (MsgFinish.RISCV64.layout p) (target r.link r.initial.pc .copyRemote) w.remote w.second w.remoteTrace ∧
  ∃ c : DeriveKeys.RISCV64.Invocation K.kdf, KdfAccess r i w.issued c ∧
    RAMFrame c.world.ordinary c.world.entered w.out ∧
    ∀ e ∈ w.log.events, e.Within c.world.memory.observed

theorem KdfPath.safe {w} (h : KdfPath r K i j pt s m w) :
    w.safe r K i := by
  have a := h.copies.first.copied
  have b := h.copies.second.copied
  obtain ⟨c,env,tick,grant,run⟩ := h.run
  obtain ⟨_,returned⟩ := run.run
  exact ⟨_root_.RISCV64.discv5_copy.equal.memorySafety _ _ _ _ _ a.start.grant a.ran,
    _root_.RISCV64.discv5_copy.equal.memorySafety _ _ _ _ _ b.start.grant b.ran,
    c,grant,returned.live.frame,returned.recorded.1.safe⟩

variable {H : AuthPlan}

def AuthStates.safe (w : AuthStates) (r : Runtime layout ordinary) (H : AuthPlan) (s : CPU) (m : RegisterMachine) : Prop :=
  ∃ c : IDSign.RISCV64.Invocation H.program,
    Invoked r 60 .sign .sign s m c.entered ∧ ∀ e ∈ w.events, e.Within c.layout.observed

theorem AuthPath.safe {w} (h : AuthPath r H i j pt keys s m w) :
    w.safe r H s m := by
  obtain ⟨c,env,tick,issued,run⟩ := h.call
  obtain ⟨_,scheduled⟩ := run.run
  exact ⟨c,issued,scheduled.1.within c.resources c.covered⟩

end Discv5.OnWhoareyou.RISCV64
