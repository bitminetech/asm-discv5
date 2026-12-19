import ImportedProofs.Discv5OnHandshake.ARM64Host

namespace Discv5.OnHandshake.ARM64
open Arm64 Discv5.Baseline
open Discv5.Bucket.ARM64 (Access continuation add_imm)
open Discv5.Action.ARM64 (move_gpr)

set_option maxRecDepth 38000
set_option maxHeartbeats 2000000

open SendMessage (Layout)
open OnMessagePacket (Intact resumeSP PacketData)

open OnMessagePacket (marker challengeSlot)

open RequestDispatch (Chain)
open EthLibIdentity.Networking.Discv5 (SessionKeys)
open Crypto.ARM64.Imported (InstructionObservation)

open Crypto.Baseline (CallAccess)
open Crypto.ARM64.Imported (observedAccessEvent)

variable {l : Layout} {code : Word → Prop} {d : SendMessage.Input}
  {b : HandleMessage.Directory} {initial s t u : State} {i : Input} {c : Driver l code d b initial}


open PacketEncode.ARM64 (fixedRegs platform_of_kept)
open PacketEncode (SameBytes)

theorem start_segment {rest : List (Part Access)}
    (v : l.Valid d) (arch : l.isa = .arm64) (host : Host c i)
    (data : ChallengeView l i initial.mem)
    (parts : (plan l initial).parts i =
      .native (plan l initial).enter :: .native ((plan l initial).call .probe) :: rest) :
    ∃ t q, Segment c i [.native (plan l initial).enter] initial t ∧
      Awaiting c i rest q .probe t ∧ Intact l initial.mem t.mem ∧
      q.work = l.scratch.base ∧ q.state = l.state := by
  have plat := host.platform
  obtain ⟨path,pc,sp,stable,q,work,state,args⟩ :=
    enter_handshake v arch plat.origin plat.entry plat.work data host.start
  have segment := native_segment (c := c) (i := i) path
  have prior : Prefix c i ([.native (plan l initial).enter] ++
      (.native ((plan l initial).call .probe) :: rest)) initial :=
    ⟨[],[],parts,.nil _⟩
  refine ⟨_,q,segment,⟨⟨prior.advance segment,?_,?_⟩,pc,sp,args⟩,stable,work,state⟩
  · exact SameBytes.refl _ (OnMessagePacket.saves_inside v).1
  · rfl

theorem exit_segment {q : Pointers}
    (v : l.Valid d) (arch : l.isa = .arm64) (host : Host c i)
    (x : Progress c i (plan l initial).exit s)
    (pos : Positioned initial l q (resumeSite .dispatch) s) :
    ∃ t, Segment c i (plan l initial).exit s t ∧ t.mem = s.mem ∧
      OnPing.ARM64.Returned initial t := by
  have plat := host.platform
  obtain ⟨t,path,pc,sp,live,mem,_,saved,reserved,machine⟩ :=
    leave_handshake v arch plat.origin plat.entry pos.cursor pos.sp x.saves
      (plat.exit s x.visit pos.cursor.pc)
  exact ⟨t,native_segment path,mem,pc,sp,live,saved,
    (platform_of_kept machine reserved).trans x.fixed⟩

end Discv5.OnHandshake.ARM64
