import ImportedProofs.Secp256k1Sign.WhoJourneyFetchARM64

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

open Discv5.PacketEncode.ARM64 (checkTrace instructionBound)
open Discv5.RequestsResend.ARM64 (Driver Boundary Allowance Event Execution)

variable {P : WirePlan} {w : WireStates}


open Discv5.Copy.ARM64 in
def CopySafe (s t : State)
    (trace : List Copy.ARM64.Observation) :=
    (∀ event ∈ trace, Granted s event) ∧
    (∀ a, ¬Within (destination s) (size s) a → t.mem.cells a = s.mem.cells a) ∧
    (∀ a, t.mem.perm a = s.mem.perm a)

open Discv5.SendPacket.ARM64 in
def QueueSafe (s t : State)
    (trace : SendPacket.ARM64.Transcript) :=
    (∀ e ∈ trace.body, BodyGranted s e) ∧
    (∀ e ∈ trace.action.body, s.mem.canExec e.pc 4 = true ∧ span (actionCode s) e.pc 4 ∧
      (∀ a w, e.read = some (a,w) → span (actionStack s) a w ∨
        span (Discv5.Action.ARM64.scratchLoan s) a w ∨ span (Discv5.Action.ARM64.loan s) a w) ∧
      (∀ a w, e.write = some (a,w) → s.mem.canWrite a w = true ∧
        (span (actionStack s) a w ∨ span (Discv5.Action.ARM64.loan s) a w))) ∧
    (∀ e ∈ trace.action.child, s.mem.canExec e.pc 4 = true ∧ span (zeroCode s) e.pc 4 ∧
      ∀ a w, e.write = some (a,w) → s.mem.canWrite a w = true ∧ span (Discv5.Action.ARM64.loan s) a w) ∧
    (∀ e ∈ trace.endpointCopy, CopyGranted s (endpoint s) e) ∧
    (∀ e ∈ trace.copy, CopyGranted s (input s) e) ∧
    (∀ a, t.mem.perm a = s.mem.perm a)

def WireStates.scanSafe (w : WireStates) (l : LinkLayout) (P : WirePlan) (i : Input) (j : Fin 32)
    (keys : SessionKeys) (code : Address → Prop) :=
  ∃ driver : Driver (forResend i).layout
      (forwarded i keys w.output) j (scanLoan i.layout code) (invokeSite l .resend w.delivery.copied),
    Boundary driver ∧ (∀ k, (driver k).bind = P.bind k) ∧
    Execution driver w.events.scan w.delivery.scanned ∧
    RequestsResend.ARM64.Protected driver w.events.scan w.delivery.scanned

def WireStates.safe (w : WireStates) (l : LinkLayout) (P : WirePlan)
    (i : Input) (j : Fin 32) (pt : Vector UInt8 33) (keys : SessionKeys) (sig : ByteArray) (code : Address → Prop)
    (t : State) : Prop :=
  let text := SendMessage.encoderLoan i.layout code
  PacketEncode.Touch.Covered (encoder i j.val) i.layout.frame text
    (w.history.operands (checkTrace P.children (encoder i j.val) t (OnWhoareyou.packet i j.val pt keys sig))) ∧
  w.history.Loans (encoder i j.val) i.layout.frame text ∧
  QueueSafe (invokeSite l .send (afterEncoding l w.encoded))
    w.delivery.queued w.events.queue ∧
  CopySafe (invokeSite l .copyNonce w.delivery.queued)
    w.delivery.copied w.events.nonce ∧
  w.scanSafe l P i j keys code

theorem Transmitted.safe (h : Transmitted l P s i j pt keys sig code t w) :
    w.safe l P i j pt keys sig code t := by
  obtain ⟨peer,tick,run⟩ := h.packet.execute
  have covered := _root_.ARM64.discv5_packet_encode.equal.memorySafety.2.2.2.2
    _ _ _ _ _ _ peer tick _ h.packet.rights _ _ run
  have d := h.delivered
  obtain ⟨driver,permit,binding,scan,_⟩ := d.run
  exact ⟨covered.1,covered.2,
    _root_.ARM64.discv5_send_packet.equal.memorySafety _ _ _ _ d.rights.entry d.queue.run,
    _root_.ARM64.discv5_copy.equal.memorySafety _ _ _ d.enter d.copied,
    driver,permit,binding,scan,
    _root_.ARM64.discv5_requests_resend.equal.memorySafety.2 _ _ _ _ _ driver permit _ _ scan⟩

end Discv5.OnWhoareyou.ARM64
