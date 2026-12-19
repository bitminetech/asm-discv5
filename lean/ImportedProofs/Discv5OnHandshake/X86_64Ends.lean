import ImportedProofs.Discv5OnHandshake.X86_64Host

namespace Discv5.OnHandshake.X86_64
open X86 Discv5.Baseline
open Discv5.NodeAdd.X86_64 (Access continuation)

set_option maxRecDepth 38000
set_option maxHeartbeats 2000000

open SendMessage (Layout)
open OnMessagePacket (Intact resumeSP PacketData)

open OnMessagePacket (marker challengeSlot)

open RequestDispatch (Chain)
open EthLibIdentity.Networking.Discv5 (SessionKeys)


open Crypto.X86_64 (byteView ReportedAccess)
open Crypto.Baseline (CallAccess)

variable {auth : MsgFinish.X86_64.Authority} {l : Layout} {code : Word → Prop} {d : SendMessage.Input}
  {b : HandleMessage.Directory} {initial s t u : Cpu} {i : Input} {c : Driver auth l code d b initial}


open PacketEncode.X86_64 (fixedRegs platform_of_kept)
open PacketEncode (SameBytes)

theorem start_segment {rest : List (Part Access)}
    (v : l.Valid d) (arch : l.isa = .x86_64) (host : Host c i)
    (data : ChallengeView l i (byteView initial.mem))
    (parts : (plan l initial).parts i =
      .native (plan l initial).enter :: .native ((plan l initial).call .probe) :: rest) :
    ∃ t q, Segment c i [.native (plan l initial).enter] initial t ∧
      Awaiting c i rest q .probe t ∧ Intact l (byteView initial.mem) (byteView t.mem) ∧
      q.work = l.scratch.base ∧ q.state = l.state := by
  have plat := host.platform
  obtain ⟨path,pc,sp,stable,q,work,state,args⟩ :=
    enter_handshake v arch plat.origin plat.entry plat.work data
  have segment := native_segment (c := c) (i := i) path
  have prior : Prefix c i ([.native (plan l initial).enter] ++
      (.native ((plan l initial).call .probe) :: rest)) initial :=
    ⟨[],[],parts,.nil _⟩
  refine ⟨_,q,segment,⟨⟨prior.advance segment,?_,?_⟩,pc,sp,args⟩,stable,work,state⟩
  · exact SameBytes.refl _ (OnMessagePacket.saves_inside v).1
  · rfl

theorem exit_segment {q : Pointers}
    (v : l.Valid d) (arch : l.isa = .x86_64) (host : Host c i)
    (x : Progress c i (plan l initial).exit s)
    (pos : Positioned initial l q (resumeSite .dispatch) s) :
    ∃ t, Segment c i (plan l initial).exit s t ∧ t.mem = s.mem ∧
      OnPing.X86_64.Returned initial t := by
  have plat := host.platform
  obtain ⟨t,path,pc,sp,live,mem,_,saved,machine⟩ :=
    leave_handshake v arch plat.origin plat.entry pos.cursor pos.sp x.saves
      plat.exit
  exact ⟨t,native_segment path,mem,pc,sp,live,saved,
    (platform_of_kept machine).trans x.fixed⟩

end Discv5.OnHandshake.X86_64
