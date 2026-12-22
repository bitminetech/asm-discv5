import ImportedProofs.Secp256k1Sign.WhoWireSafetyX86_64

namespace Discv5.OnWhoareyou.X86_64

open X86
open Crypto.X86_64 (byteView)
open Discv5.Baseline (Address)
open EthLibIdentity.Networking.Discv5 (SessionKeys)
open Crypto.P256.PointLoad.X86_64 (parentTrace)

set_option maxHeartbeats 4200000
set_option maxRecDepth 46000
attribute [local irreducible] invokeSite PacketEncode.reference IDSign.reference publicKey

variable {l : LinkLayout} {s t u v : Cpu} {i k : Input} {j : Fin 32}
    {pt qt : Vector UInt8 33} {keys keys' : SessionKeys} {sig sig' : ByteArray}
    {code : Address → Prop} {actual : Nat} {bind : Fin 32 → SendMessage.X86_64.Binding}

open Discv5.PacketEncode.X86_64 (Peer)

variable {R : ReplyPlan} {w : ReplyStates}

open Discv5.StoreBE.X86_64 in
def CounterSafe (base : Address) (s t : Cpu)
    (trace : List StoreBE.X86_64.Observation) :=
    (∀ event ∈ trace, event.leaf = true ∧
      ∀ i, i < event.width → (codeRegion base).Contains (event.fetch + BitVec.ofNat 64 i)) ∧
    trace.filterMap Observation.read = [(s.regs.rsp, 8)] ∧
    (∀ a ∈ trace.filterMap Observation.write, (output s).Contains a) ∧
    (∀ a, ¬(output s).Contains a → t.mem.read a = s.mem.read a)

def ReplyStates.safe (w : ReplyStates) (l : LinkLayout) (R : ReplyPlan)
    (s t : Cpu) (i : Input) (j : Fin 32) (pt : Vector UInt8 33) (keys : SessionKeys)
    (sig : ByteArray) (code : Address → Prop) : Prop :=
  let b := w.rest.rest
  let c := b.rest
  let v := c.rest
  let f := v.message
  CopySafe R.draw.wire.copy (invokeSite l .copyPoint t) w.copied w.events ∧
  (∀ e ∈ w.rest.events, SessionPut.ExpectedX86_64.Granted R.owner (invokeSite l .install w.copied) e) ∧
  Random.X86_64.AuthorizedTrace R.draw.wire.auth b.events ∧
  CopySafe R.draw.wire.copy (invokeSite l .copyId b.drawn) b.copied b.copy ∧
  CounterSafe (target l s.rip .storeCounter) (invokeSite l .storeCounter b.copied) c.stored c.counter ∧
  Random.X86_64.AuthorizedTrace R.draw.wire.auth c.events ∧
  (if older i then CopySafe R.draw.wire.copy (invokeSite l .copyRecord (checkRecord c.drawn)) v.atMessage v.events else v.events = []) ∧
  (∀ e ∈ f.events, RequestMessage.X86_64.Granted R.draw.wire.finish (invokeSite l .message v.atMessage) e) ∧
  f.wire.safe l R.draw.wire i j pt keys sig code (invokeSite l .encode f.returned)

theorem ReplyRun.safe (h : ReplyRun l R s i j pt keys sig code t w) :
    w.safe l R s t i j pt keys sig code := by
  have install := h.rest.path
  have b := h.rest.rest.path
  have c := h.rest.rest.rest.path
  have v := h.rest.rest.rest.rest
  have f := v.message.path
  refine ⟨_root_.X86_64.discv5_copy.equal.memorySafety _ _ _ _ h.copied.start.entry h.copied.run,
    (_root_.X86_64.discv5_session_put.equal.memorySafety _ _ _ _ _ _ _ install.start.entry install.run).2.1,
    (_root_.X86_64.discv5_random.equal.memorySafety _ _ _ _ _ _ _ b.draw.start.grant b.draw.run.1).2,
    _root_.X86_64.discv5_copy.equal.memorySafety _ _ _ _ b.start.entry b.sent.run,
    _root_.X86_64.discv5_store_be.equal.memorySafety _ _ _ _ c.store.entry c.store.run,
    (_root_.X86_64.discv5_random.equal.memorySafety _ _ _ _ _ _ _ c.draw.start.grant c.draw.run.1).2,?_,
    (_root_.X86_64.discv5_request_message.equal.memorySafety _ _ _ _ f.start.entry f.result.run).1,
    v.message.finish.safe⟩
  split
  next yes =>
    obtain ⟨start,run⟩ := v.record.copy yes
    exact _root_.X86_64.discv5_copy.equal.memorySafety _ _ _ _ start.entry run
  next no => exact (v.record.skip (Bool.eq_false_iff.mpr no)).2

end Discv5.OnWhoareyou.X86_64
