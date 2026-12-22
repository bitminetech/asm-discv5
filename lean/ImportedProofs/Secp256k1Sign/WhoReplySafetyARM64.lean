import ImportedProofs.Secp256k1Sign.WhoWireSafetyARM64

namespace Discv5.OnWhoareyou.ARM64

open Arm64 Crypto.ARM64.Imported
open Discv5.Baseline (Address)
open EthLibIdentity.Networking.Discv5 (SessionKeys)
open Crypto.HMACSHA256.ARM64 (decodedEvents)

set_option maxHeartbeats 4200000
set_option maxRecDepth 46000
attribute [local irreducible] invokeSite PacketEncode.reference IDSign.reference publicKey

variable {l : LinkLayout} {s t u v : State} {i k : Input} {j : Fin 32}
    {pt qt : Vector UInt8 33} {keys keys' : SessionKeys} {sig sig' : ByteArray}
    {code : Address → Prop} {actual : Nat} {bind : Fin 32 → SendMessage.ARM64.Binding}

open Discv5.PacketEncode.ARM64 (Peer)

variable {R : ReplyPlan} {w : ReplyStates}

open SessionPut.ExpectedARM64 in
def InstallSafe (base : Address) (s : State) (events : List SessionPut.ARM64.Access) :=
  ∀ e ∈ events,
    (∀ j < 4, Protected base s (e.pc + BitVec.ofNat 64 j)) ∧
    (∀ p w, (e.read = some (p,w) ∨ e.write = some (p,w)) → ∀ i < w, DataRegion base s (p+BitVec.ofNat 64 i)) ∧
    (∀ p w, e.write = some (p,w) → ∀ i < w, WriteRegion base s (p+BitVec.ofNat 64 i))

def DrawSafe (base sha copy : Address) (s : State) (events : List InstructionObservation) :=
  ∀ e ∈ events, Crypto.Baseline.CallAccess (Random.ARM64.scope base sha copy s) (observedAccessEvent e)

open Discv5.StoreBE.ARM64 in
def CounterSafe (base : Address) (s t : State)
    (trace : List StoreBE.ARM64.Observation) :=
    (∀ event ∈ trace, event.leaf = true ∧ event.granted = true ∧
      ∀ i, i < 4 → (codeRegion base).Contains (event.fetch + BitVec.ofNat 64 i)) ∧
    (∀ a ∈ trace.filterMap Observation.write, (output s).Contains a) ∧
    (∀ a, ¬(output s).Contains a → t.mem.cells a = s.mem.cells a)

def ReplyStates.safe (w : ReplyStates) (l : LinkLayout) (R : ReplyPlan)
    (s t : State) (i : Input) (j : Fin 32) (pt : Vector UInt8 33) (keys : SessionKeys)
    (sig : ByteArray) (code : Address → Prop) : Prop :=
  let b := w.rest.rest
  let c := b.rest
  let v := c.rest
  let f := v.message
  CopySafe (invokeSite l .copyPoint t) w.copied w.events ∧
  (InstallSafe (target l s.pc .install) (invokeSite l .install w.copied) w.rest.events) ∧
  DrawSafe (target l s.pc .drawIV) R.draw.sha R.draw.copy (invokeSite l .drawIV w.rest.installed) b.events ∧
  CopySafe (invokeSite l .copyId b.drawn) b.copied b.copy ∧
  CounterSafe (target l s.pc .storeCounter) (invokeSite l .storeCounter b.copied) c.stored c.counter ∧
  DrawSafe (target l s.pc .drawTail) R.draw.sha R.draw.copy (invokeSite l .drawTail c.stored) c.events ∧
  (if older i then CopySafe (invokeSite l .copyRecord (checkRecord c.drawn)) v.atMessage v.events else v.events = []) ∧
  (∀ e ∈ f.events, RequestMessage.ARM64.Granted (invokeSite l .message v.atMessage) e) ∧
  f.wire.safe l R.draw.wire i j pt keys sig code (invokeSite l .encode f.returned)

theorem ReplyRun.safe (h : ReplyRun l R s i j pt keys sig code t w) :
    w.safe l R s t i j pt keys sig code := by
  have install := h.rest.path
  have b := h.rest.rest.path
  have c := h.rest.rest.rest.path
  have v := h.rest.rest.rest.rest
  have f := v.message.path
  refine ⟨_root_.ARM64.discv5_copy.equal.memorySafety _ _ _ h.copied.start.entry h.copied.run,
    (_root_.ARM64.discv5_session_put.equal.memorySafety _ _ _ _ _ install.start.entry install.run).2.1,
    (_root_.ARM64.discv5_random.equal.memorySafety _ _ _ _ _ _ _ b.draw.start.grant b.draw.run.1).2.2,
    _root_.ARM64.discv5_copy.equal.memorySafety _ _ _ b.start.entry b.sent.run,
    _root_.ARM64.discv5_store_be.equal.memorySafety _ _ _ _ _ c.store.entry c.store.run,
    (_root_.ARM64.discv5_random.equal.memorySafety _ _ _ _ _ _ _ c.draw.start.grant c.draw.run.1).2.2,?_,
    (_root_.ARM64.discv5_request_message.equal.memorySafety _ _ _ f.start.entry f.result.run).1,
    v.message.finish.safe⟩
  split
  next yes =>
    obtain ⟨start,run⟩ := v.record.copy yes
    exact _root_.ARM64.discv5_copy.equal.memorySafety _ _ _ start.entry run
  next no => exact (v.record.skip (Bool.eq_false_iff.mpr no)).2

end Discv5.OnWhoareyou.ARM64
