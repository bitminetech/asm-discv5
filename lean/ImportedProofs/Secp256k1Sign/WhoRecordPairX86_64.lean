import ImportedProofs.Secp256k1Sign.WhoRecordEntryX86_64

namespace Discv5.OnWhoareyou.X86_64

open X86
open Crypto.X86_64 (Event byteView)
open Crypto.ChaCha20.X86_64 (execute fromReg)
open Crypto.Poly1305.X86_64 (callerEnter enteredCaller entered_caller_state caller_enter_execution move move_effect)
open Crypto.P256.PointLoad.X86_64 (parentTrace Image)
open Crypto.Kzg.FrFromBytes.X86_64 (wrapperShape)
open Discv5.IDSign.X86_64 (parent_events)
open Discv5.RecordChange.X86_64 (stack_view leave_view)
open Discv5.RecordBuild.X86_64 (parent_append)
open Discv5.IDVerify.X86_64.CallerABI (returnPC Returned)
open Discv5.RequestFind.X86_64 (Authority)

set_option maxRecDepth 52000
set_option maxHeartbeats 3600000

variable {l : LinkLayout} {a b : Authority} {s t u z : Cpu} {i k : Input}
    {xs : List RequestFind.X86_64.Access}


variable {keys keys' : EthLibIdentity.Networking.Discv5.SessionKeys} {j : Nat}
open private store_imm from ImportedProofs.Secp256k1Sign.WhoDrawX86_64

variable {pt qt : Vector UInt8 33} {sig sig' : ByteArray}


open Discv5.Copy.X86_64


variable {g f : Grants}
attribute [local irreducible] IDSign.reference DeriveKeys.reference publicKey ephemeral invokeSite

theorem RecordStart.pair (x : RecordStart g l s i j pt keys sig t)
    (y : RecordStart f l u k j qt keys' sig' z)
    (pc : s.rip = u.rip) (sp : s.regs.rsp = u.regs.rsp) (pub : SearchPublic i k)
    (length : recordSize i = recordSize k) :
    ∃ v w tr, Completed (invokeSite l .copyRecord t) v tr ∧
      Completed (invokeSite l .copyRecord z) w tr ∧
      AtMessage s i j pt keys sig v ∧ AtMessage u k j qt keys' sig' w ∧
      tr.length ≤ 304 ∧ invokeEvents l .copyRecord t = invokeEvents l .copyRecord z := by
  have a := x.prepare.1
  have b := y.prepare.1
  obtain ⟨v,w,tr,left,right,_,_,bound⟩ := copy_pair x.entry y.entry (a.same b pc sp pub length)
  rw [a.len] at bound
  change tr.length = recordSize i + 4 at bound
  have count := x.input.record
  exact ⟨v,w,tr,left,right,x.advance left,y.advance right,by omega,x.events y pc sp pub⟩

end Discv5.OnWhoareyou.X86_64
