import Requirements.Discv5OnWhoareyouX86_64
import ImportedProofs.Secp256k1Sign.WhoEmptyRightsX86_64

namespace Discv5.OnWhoareyou.X86_64.Example

open X86
open Crypto.X86_64 (byteView)
open Crypto.HMACSHA256.X86_64 (pushedMemory savedBase frame_saved_outside frame_saved_memory)
open Discv5.Baseline (Address Region)

set_option maxRecDepth 54000
set_option maxHeartbeats 5800000

def quiet (s : Crypto.Baseline.BorrowScope) : Crypto.X86_64.Environment s where
  memory _ c := c.mem
  event _ _ := ⟨fun _ => False,fun _ => False,fun _ => False,fun _ => False⟩
  keeps _ _ _ _ := rfl
  permitted _ _ := ⟨fun _ _ h => h,fun _ _ h => h,fun _ _ h => h,fun _ _ h => h⟩

def environment (k : HandshakePlan) : CallSchedule k := ⟨⟨⟨fun c => quiet c.outer,0⟩⟩,quiet,0⟩

def auth : Crypto.Baseline.Authority := ⟨fun _ => True,scope.exclusive,Empty.code⟩

def owner : KeyOwner := ⟨authority,scope,auth,quiet scope,0⟩

def parameters (k : HandshakePlan) : Parameters := ⟨.linuxNode,k,Empty.code⟩

def invocation (k : HandshakePlan) : Invocation (parameters k) where
  cpu := cpu
  owner := owner
  input := Empty.input .x86_64
  schedule := environment k
  resources := ⟨Empty.conditions _,opening,restore,by
    intro j wait
    rw [Empty.idle] at wait
    contradiction⟩
  text := access
  scope := scope
  rights := rights
  exec := Empty.code
  image := image
  loan q h := ⟨.inl (high q h),Nat.not_lt_of_ge (high q h)⟩

/-- No handshake calls execute when the table is empty. -/
def plan : HandshakePlan :=
  let children : PacketEncode.X86_64.Children := ⟨0,0,0,0⟩
  let calls : PacketEncode.X86_64.CallWords := ⟨0,0,0,0,0,0,0,0,0,0,0,0,0,0,0⟩
  let copy : Copy.X86_64.Grants := ⟨Empty.code,auth.readable,auth.writable⟩
  let send : SendPacket.X86_64.Grants := ⟨Empty.code,auth.readable,auth.writable⟩
  let find : SessionFind.X86_64.Authority := ⟨authority.toAuthority,authority.write⟩
  let finish : MsgFinish.X86_64.Authority := ⟨auth.readable,auth.writable,Empty.code⟩
  let wire : WirePlan := ⟨children,calls,copy,auth,send,finish,2048,
    fun _ => ⟨0,0,auth,copy,find,send,children,calls⟩⟩
  let draw : DrawPlan := ⟨wire,0,0⟩
  ⟨⟨⟨draw,find,copy,copy⟩,.linuxNode,0,fun _ => False⟩,.linuxNode⟩

theorem inhabited : Nonempty (Invocation (parameters plan)) := ⟨invocation plan⟩

theorem witness :
    ∃ (p : Parameters) (a : Invocation p) (z : Journey),
      waiting a.input = none ∧ reference a.input = [] ∧ Ran a z ∧ Agrees a z ∧
      Returns a z ∧ Safe a z ∧ Bounded a z := by
  let a := invocation plan
  obtain ⟨z,run⟩ := a.resources.run a.schedule
  exact ⟨_,a,z,Empty.idle _,Empty.unchanged _,run,run.finished.correct,run.finished.abi,
    ⟨run.fetches a.resources a.text a.loan a.image,run.safe,run.protected a.resources a.rights⟩,run.bounded⟩

end Discv5.OnWhoareyou.X86_64.Example
