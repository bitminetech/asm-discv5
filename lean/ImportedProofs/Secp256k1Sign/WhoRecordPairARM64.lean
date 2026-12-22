import ImportedProofs.Secp256k1Sign.WhoRecordEntryARM64

namespace Discv5.OnWhoareyou.ARM64

open Arm64 Crypto.ARM64.Imported
open Crypto.HMACSHA256.ARM64 (decodedEvents decodedEvents_append frameEnterEvents frameReturnEvents
  save_code_events saveCode enteredState enter_code)
open Crypto.X25519.Mul.ARM64 (mov)
open Crypto.P256.ModPow.ARM64 (address)
open Discv5.Imported.Secp256k1LiftX.ARM64 (SaveAccess)
open Discv5.Baseline (Address)
open Discv5.RecordBuild.ARM64 (observation Returned)
open Discv5.RecordChange.ARM64 (event_cons leave_events)
open Discv5.IDVerify.ARM64 (move_effect address_effect run_cons)

set_option maxRecDepth 46000
set_option maxHeartbeats 3500000

variable {l : LinkLayout} {s t u z : State} {i k : Input}
    {xs : List RequestFind.ARM64.Access}

open private imm add_offset from ImportedProofs.Secp256k1Sign.WhoDrawARM64
open Discv5.RecordBuild.ARM64 (read_word)
open Discv5.RecordChange.ARM64 (linear)


variable {keys keys' : EthLibIdentity.Networking.Discv5.SessionKeys} {j : Nat}
open private store_word from ImportedProofs.Secp256k1Sign.WhoDrawARM64


open private put_word from ImportedProofs.Secp256k1Sign.WhoPacketARM64
variable {pt qt : Vector UInt8 33} {sig sig' : ByteArray}


open Discv5.Copy.ARM64



attribute [local irreducible] IDSign.reference DeriveKeys.reference publicKey ephemeral invokeSite

theorem RecordStart.pair (x : RecordStart l s i j pt keys sig t)
    (y : RecordStart l u k j qt keys' sig' z)
    (pc : s.pc = u.pc) (sp : s.sp = u.sp) (pub : SearchPublic i k)
    (length : recordSize i = recordSize k) :
    ∃ v w tr, Completed (invokeSite l .copyRecord t) v tr ∧
      Completed (invokeSite l .copyRecord z) w tr ∧
      AtMessage s i j pt keys sig v ∧ AtMessage u k j qt keys' sig' w ∧
      tr.length ≤ 1504 ∧ invokeEvents l .copyRecord t = invokeEvents l .copyRecord z := by
  have a := x.prepare.1
  have b := y.prepare.1
  obtain ⟨v,w,tr,left,right,_,_,bound⟩ := copy_pair x.entry y.entry (a.same b pc sp pub length)
  rw [a.len] at bound

  have count := x.input.record
  exact ⟨v,w,tr,left,right,x.advance left,y.advance right,by omega,x.events y pc sp pub⟩

end Discv5.OnWhoareyou.ARM64
