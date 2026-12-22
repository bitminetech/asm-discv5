import ImportedProofs.Secp256k1Sign.WhoScanFinishARM64
import ImportedProofs.Secp256k1Sign.WhoDeliveryInput

namespace Discv5.OnWhoareyou.ARM64

open Arm64 Crypto.ARM64.Imported
open Discv5.Baseline (Address)
open EthLibIdentity.Networking.Discv5 (SessionKeys)
open Discv5.RequestsResend.ARM64 (Driver Boundary Execution Settlement Event)
open Discv5.SendPacket.ARM64 (Transcript executionBound)
open Crypto.HMACSHA256.ARM64 (decodedEvents)

set_option maxHeartbeats 4200000
set_option maxRecDepth 46000
attribute [local irreducible] invokeSite PacketEncode.reference IDSign.reference publicKey

variable {l : LinkLayout} {s t u v : State} {i k : Input} {j : Fin 32}
    {pt qt : Vector UInt8 33} {keys keys' : SessionKeys} {sig sig' : ByteArray}
    {code : Address → Prop} {actual : Nat} {bind : Fin 32 → SendMessage.ARM64.Binding}

structure DeliveryStates where
  queued : State
  copied : State
  scanned : State

structure DeliveryTrace where
  queue : Transcript
  nonce : List Copy.ARM64.Observation
  scan : List Event

def DeliveryStates.observations (r : DeliveryStates) (l : LinkLayout) (v : State) :=
  (invokeEvents l .send v,invokeEvents l .copyNonce r.queued,invokeEvents l .resend r.copied,
    decodedEvents (block l .exit) r.scanned)

def ScanHost (bind : Fin 32 → SendMessage.ARM64.Binding) (frame : SendMessage.Layout)
    (send : SendMessage.Input) (j : Fin 32) (loan : Address → Prop) (v : State) :=
  ∃ c : Driver frame send j loan v, Boundary c ∧ (∀ a, (c a).bind = bind a) ∧
    ∀ es z, Execution c es z →
      ∀ b : Fin 12, z.mem.canRead (z.sp + BitVec.ofNat 64 (8 * b.val)) 8 = true

structure DeliveryAccess (l : LinkLayout) (actual : Nat) (bind : Fin 32 → SendMessage.ARM64.Binding)
    (s : State) (i : Input) (j : Fin 32) (pt : Vector UInt8 33) (keys : SessionKeys) (sig : ByteArray)
    (code : Address → Prop) (v : State) : Prop where
  ret : ScanReturn s i
  send : SendRights actual s i (invokeSite l .send v)
  copy : ∀ {out x tr}, SendStart l s i j pt keys sig out (invokeSite l .send v) →
    AfterSend s i j keys out (invokeSite l .send v) x tr →
    Copy.ARM64.Entry (invokeSite l .copyNonce x)
  stamp : ∀ {out x tr y xs}, SendStart l s i j pt keys sig out (invokeSite l .send v) →
    AfterSend s i j keys out (invokeSite l .send v) x tr →
    Copy.ARM64.Completed (invokeSite l .copyNonce x) y xs → StampAccess y
  scan : ∀ {out x tr y xs}, SendStart l s i j pt keys sig out (invokeSite l .send v) →
    AfterSend s i j keys out (invokeSite l .send v) x tr →
    Copy.ARM64.Completed (invokeSite l .copyNonce x) y xs →
    AtScan l s i j keys out (invokeSite l .copyNonce x) (invokeSite l .resend y) →
    ScanHost bind (forResend i).layout (forwarded i keys out) j (scanLoan i.layout code) (invokeSite l .resend y)

structure DeliveryRun (l : LinkLayout) (actual : Nat) (bind : Fin 32 → SendMessage.ARM64.Binding)
    (s : State) (i : Input) (j : Fin 32) (pt : Vector UInt8 33) (keys : SessionKeys) (sig : ByteArray)
    (out : PacketEncode.Output) (code : Address → Prop) (v : State)
    (r : DeliveryStates) (tr : DeliveryTrace) : Prop where
  issued : SendStart l s i j pt keys sig out (invokeSite l .send v)
  queue : AfterSend s i j keys out (invokeSite l .send v) r.queued tr.queue
  rights : SendRights actual s i (invokeSite l .send v)
  nonce : NonceStart l s i j keys out (invokeSite l .copyNonce r.queued)
  enter : Copy.ARM64.Entry (invokeSite l .copyNonce r.queued)
  copied : Copy.ARM64.Completed (invokeSite l .copyNonce r.queued) r.copied tr.nonce
  stamp : StampAccess r.copied
  scan : AtScan l s i j keys out (invokeSite l .copyNonce r.queued) (invokeSite l .resend r.copied)
  run : ∃ c : Driver (forResend i).layout (forwarded i keys out) j (scanLoan i.layout code)
      (invokeSite l .resend r.copied), Boundary c ∧ (∀ a, (c a).bind = bind a) ∧
      Execution c tr.scan r.scanned ∧ Settlement c tr.scan r.scanned
  result : Sent l s i (scanLoan i.layout code) r.scanned

end Discv5.OnWhoareyou.ARM64
