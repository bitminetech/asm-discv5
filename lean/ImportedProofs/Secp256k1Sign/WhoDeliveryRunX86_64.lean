import ImportedProofs.Secp256k1Sign.WhoScanFinishX86_64
import ImportedProofs.Secp256k1Sign.WhoDeliveryInput

namespace Discv5.OnWhoareyou.X86_64

open X86
open Crypto.X86_64 (byteView)
open Discv5.Baseline (Address)
open EthLibIdentity.Networking.Discv5 (SessionKeys)
open Discv5.RequestsResend.X86_64 (Driver Boundary Execution Settlement Event)
open Discv5.SendPacket.X86_64 (Transcript)
open Crypto.P256.PointLoad.X86_64 (parentTrace)

set_option maxHeartbeats 4200000
set_option maxRecDepth 46000
attribute [local irreducible] invokeSite PacketEncode.reference IDSign.reference publicKey

variable {l : LinkLayout} {s t u v : Cpu} {i k : Input} {j : Fin 32}
    {pt qt : Vector UInt8 33} {keys keys' : SessionKeys} {sig sig' : ByteArray}
    {code : Address → Prop} {actual : Nat} {bind : Fin 32 → SendMessage.X86_64.Binding}

structure DeliveryStates where
  queued : Cpu
  copied : Cpu
  scanned : Cpu

structure DeliveryTrace where
  queue : Transcript
  nonce : List Copy.X86_64.Observation
  scan : List Event

def DeliveryStates.observations (r : DeliveryStates) (l : LinkLayout) (v : Cpu) :=
  (invokeEvents l .send v,invokeEvents l .copyNonce r.queued,invokeEvents l .resend r.copied,
    parentTrace (block l .exit) r.scanned)

def ScanHost (auth : MsgFinish.X86_64.Authority) (bind : Fin 32 → SendMessage.X86_64.Binding) (frame : SendMessage.Layout)
    (send : SendMessage.Input) (j : Fin 32) (loan : Address → Prop) (v : Cpu) :=
  ∃ c : Driver frame send j loan v, Boundary auth c ∧ (∀ a, (c a).bind = bind a)

structure DeliveryAccess (l : LinkLayout) (actual : Nat) (permissions : SendPacket.X86_64.Grants)
    (copyPerm : Copy.X86_64.Grants) (auth : MsgFinish.X86_64.Authority) (bind : Fin 32 → SendMessage.X86_64.Binding)
    (s : Cpu) (i : Input) (j : Fin 32) (pt : Vector UInt8 33) (keys : SessionKeys) (sig : ByteArray)
    (code : Address → Prop) (v : Cpu) : Prop where
  ret : ScanReturn s i
  sendPC : canonical (target l s.rip .send) = true
  noncePC : canonical (target l s.rip .copyNonce) = true
  scanPC : canonical (target l s.rip .resend) = true
  clear : PushClear s i
  safe : PushSafe s i
  send : SendRights permissions actual s i (invokeSite l .send v)
  copy : ∀ {out x tr}, SendStart l s i j pt keys sig out (invokeSite l .send v) →
    AfterSend s i j keys out (invokeSite l .send v) x tr →
    Copy.X86_64.Entry copyPerm (invokeSite l .copyNonce x)
  scan : ∀ {out x tr y xs}, SendStart l s i j pt keys sig out (invokeSite l .send v) →
    AfterSend s i j keys out (invokeSite l .send v) x tr →
    Copy.X86_64.Completed (invokeSite l .copyNonce x) y xs →
    AtScan l s i j keys out (invokeSite l .copyNonce x) (invokeSite l .resend y) →
    ScanHost auth bind (forResend i).layout (forwarded i keys out) j (scanLoan i.layout code) (invokeSite l .resend y)

structure DeliveryRun (l : LinkLayout) (actual : Nat) (permissions : SendPacket.X86_64.Grants)
    (copyPerm : Copy.X86_64.Grants) (auth : MsgFinish.X86_64.Authority) (bind : Fin 32 → SendMessage.X86_64.Binding)
    (s : Cpu) (i : Input) (j : Fin 32) (pt : Vector UInt8 33) (keys : SessionKeys) (sig : ByteArray)
    (out : PacketEncode.Output) (code : Address → Prop) (v : Cpu)
    (r : DeliveryStates) (tr : DeliveryTrace) : Prop where
  issued : SendStart l s i j pt keys sig out (invokeSite l .send v)
  queue : AfterSend s i j keys out (invokeSite l .send v) r.queued tr.queue
  rights : SendRights permissions actual s i (invokeSite l .send v)
  nonce : NonceStart l s i j keys out (invokeSite l .copyNonce r.queued)
  enter : Copy.X86_64.Entry copyPerm (invokeSite l .copyNonce r.queued)
  copied : Copy.X86_64.Completed (invokeSite l .copyNonce r.queued) r.copied tr.nonce
  scan : AtScan l s i j keys out (invokeSite l .copyNonce r.queued) (invokeSite l .resend r.copied)
  run : ∃ c : Driver (forResend i).layout (forwarded i keys out) j (scanLoan i.layout code)
      (invokeSite l .resend r.copied), Boundary auth c ∧ (∀ a, (c a).bind = bind a) ∧
      Execution c tr.scan r.scanned ∧ Settlement auth c tr.scan r.scanned
  result : Sent l s i (scanLoan i.layout code) r.scanned

end Discv5.OnWhoareyou.X86_64
