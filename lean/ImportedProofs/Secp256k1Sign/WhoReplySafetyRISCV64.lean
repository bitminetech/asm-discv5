import ImportedProofs.Secp256k1Sign.WhoWireSafetyRISCV64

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

variable {R : ReplyPlan} {w : ReplyStates}

open Discv5.RISCV64.LinuxRAM

open Discv5.Random.RISCV64 in
def DrawSafe (p : Placement) (a : DrawSpace) (link : Hash.RISCV64.LinkedImage) (u : CPU) (m n : RegisterMachine) :=
  RAMFrame (scheduledBacking (layout := translation p a.seen a.owned) (ordinary := a.ordinary) link u (List.replicate (ticks link u) none)) m n

open Discv5.StoreBE.RISCV64 in
def CounterSafe (layout : StoreBE.RISCV64.Placement) (base : Addr) (s t : RegisterMachine)
    (trace : List StoreBE.RISCV64.Access) :=
    (∀ event ∈ trace, ∀ g ∈ event.granules, Span (codeRegion base) g.1 g.2 ∧
      ∀ j, j < g.2 → layout.executable (g.1 + BitVec.ofNat 64 j)) ∧
    (∀ addr ∈ trace.filterMap Access.write, (output s).Contains addr ∧ layout.writable addr) ∧
    (∀ physical, ¬outputBacking layout s physical → t.mem[physical]? = s.mem[physical]?) ∧
    RAMFrame layout.ordinary s t

def ReplyStates.safe (w : ReplyStates) (r : Runtime layout ordinary) (R : ReplyPlan)
    (s : CPU) (i : Input) (j : Fin 32) (pt : Vector UInt8 33) (keys : SessionKeys)
    (sig : ByteArray) (code : Addr → Prop) : Prop :=
  let b := w.rest.rest
  let c := b.rest
  let v := c.rest
  let f := v.message
  let install := putEntry r.link r.initial (pointResult r R.draw.wire.place R.point s w.copied)
  let iv := sampleEntry r.link r.initial (projection layout w.rest.installed install) .iv
  let counter := counterEntry r.link r.initial
    (senderResult r R.draw.wire.place R.sender (projection layout b.drawn iv) b.copied)
  let tail := sampleEntry r.link r.initial (projection layout c.stored counter) .suffix
  CopySafe (MsgFinish.RISCV64.layout R.draw.wire.place) (target r.link r.initial.pc .copyPoint) w.entered w.copied w.events ∧
  (SessionPut.RISCV64.GrantedTrace R.draw.wire.place w.install (target r.link r.initial.pc .install) w.rest.events) ∧
  DrawSafe R.draw.wire.place R.draw.ivArea R.draw.image iv w.rest.entered b.drawn ∧
  CopySafe (MsgFinish.RISCV64.layout R.draw.wire.place) (target r.link r.initial.pc .copyId) b.sender b.copied b.copy ∧
  CounterSafe (PacketEncode.RISCV64.seqPlacement R.draw.wire.place) (target r.link r.initial.pc .storeCounter) b.counter c.stored c.counter ∧
  DrawSafe R.draw.wire.place R.draw.tailArea R.draw.image tail c.entered c.drawn ∧
  (if older i then ∃ z, CopySafe (MsgFinish.RISCV64.layout R.draw.wire.place) (target r.link r.initial.pc .copyRecord) z v.copied v.events else v.events = []) ∧
  (∀ e ∈ f.events, RequestMessage.RISCV64.Granted R.draw.wire.place f.entered (target r.link r.initial.pc .message) e) ∧
  f.wire.safe r R.draw.wire i j pt keys sig code f.encoder

theorem ReplyRun.safe (h : ReplyRun r R i j pt keys sig code s m w) :
    w.safe r R s i j pt keys sig code := by
  have install := h.rest.path
  have b := h.rest.rest.path
  have c := h.rest.rest.rest.path
  have v := h.rest.rest.rest.rest
  have f := v.message.path
  refine ⟨_root_.RISCV64.discv5_copy.equal.memorySafety _ _ _ _ _ h.rights.grant h.copied.run,
    (_root_.RISCV64.discv5_session_put.equal.memorySafety _ _ _ _ _ install.start.rights.entry install.run).1,
    (_root_.RISCV64.discv5_random.equal.memorySafety _ _ _ _ _ _ _ _ _ b.draw.start.grant.entry b.draw.run.1).1,
    _root_.RISCV64.discv5_copy.equal.memorySafety _ _ _ _ _ b.rights.grant b.sent.run,
    _root_.RISCV64.discv5_store_be.equal.memorySafety _ _ _ _ _ c.store.entry c.store.run,
    (_root_.RISCV64.discv5_random.equal.memorySafety _ _ _ _ _ _ _ _ _ c.draw.start.grant.entry c.draw.run.1).1,?_,
    (_root_.RISCV64.discv5_request_message.equal.memorySafety _ _ _ _ _ f.start.rights.entry f.executed).1,
    v.message.finish.safe⟩
  split
  next yes =>
    obtain ⟨z,_,grant,run,_⟩ := v.record.copy yes
    exact ⟨z,_root_.RISCV64.discv5_copy.equal.memorySafety _ _ _ _ _ grant.grant run.run⟩
  next no => exact (v.record.skip (Bool.eq_false_iff.mpr no)).2.2

end Discv5.OnWhoareyou.RISCV64
