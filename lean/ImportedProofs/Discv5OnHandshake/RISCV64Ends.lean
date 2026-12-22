import ImportedProofs.Discv5OnMessagePacket.RISCV64Preserved
import ImportedProofs.Discv5OnHandshake.RISCV64Host

namespace Discv5.OnHandshake.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM Discv5.RISCV64.LinkedFetch
open Discv5.LogDistance.RISCV64 (Machine Site Encoding link)
open Discv5.Bucket.RISCV64 (Placement view stack stackPointer savedGpr Stable Access observe Frame)
open Discv5.NodeAdd.RISCV64 (Kept volatile branchState)
open Discv5.SetEndpoint.RISCV64 (decodeGPR branchTaken)
open Discv5.Bucket.RISCV64 (advanceData)

set_option maxRecDepth 38000
set_option maxHeartbeats 2000000

open SendMessage (Layout)
open OnMessagePacket (Intact resumeSP PacketData)

open OnMessagePacket (marker challengeSlot)

open RequestDispatch (Chain)
open EthLibIdentity.Networking.Discv5 (SessionKeys)
open Discv5.Hash.RISCV64 (LinkedImage)
open Discv5.Reseed.RISCV64 (TranslatedMemory)
open Crypto.RISCV64 (CPU)

open PacketEncode.RISCV64 (ramView)
open OnMessagePacket.RISCV64 (Projection)

variable {p : Placement} {linked : LinkedImage} {l : Layout} {code : Word → Prop} {d : SendMessage.Input}
  {b : HandleMessage.Directory} {initial s t u : Machine} {i : Input} {c : Driver p linked l code d b initial}


open PacketEncode.RISCV64 (fixedRegs)
open PacketEncode (SameBytes)
open Discv5.Bucket.RISCV64 (pushState)

theorem start_segment {rest : List (Part Access)}
    (v : l.Valid d) (arch : l.isa = .riscv64) (host : Host c i)
    (data : ChallengeView l i (ramView p initial))
    (parts : (plan (MessageDecrypt.RISCV64.handshakeAddress linked) l initial).parts i =
      .native (plan (MessageDecrypt.RISCV64.handshakeAddress linked) l initial).enter :: .native ((plan (MessageDecrypt.RISCV64.handshakeAddress linked) l initial).call .probe) :: rest) :
    ∃ t q, Segment c i [.native (plan (MessageDecrypt.RISCV64.handshakeAddress linked) l initial).enter] initial t ∧
      Awaiting c i rest q .probe t ∧ Intact l (ramView p initial) (ramView p t) ∧
      q.work = l.scratch.base ∧ q.state = l.state := by
  have plat := host.platform
  obtain ⟨path,pc,sp,stable,q,work,state,args⟩ :=
    enter_handshake v arch plat.origin plat.entry plat.work (fun a ha b hb => plat.unique a (.inl ha) b (.inl hb)) data
      (fun t h e => (host.start t h e).1) (fun t h e => (host.start t h e).2)
  have start := (setup plat.entry).2
  have segment := native_segment (c := c) (i := i) path
    ⟨advance_kept (advance_kept (NodeAdd.RISCV64.bucket_kept start.stable.1)
      _ .x26 _ rfl) _ .x19 _ rfl,
      (OnMessagePacket.RISCV64.NativeFrame.save (ops := _) start).ram⟩
  have prior : Prefix c i ([.native (plan (MessageDecrypt.RISCV64.handshakeAddress linked) l initial).enter] ++
      (.native ((plan (MessageDecrypt.RISCV64.handshakeAddress linked) l initial).call .probe) :: rest)) initial :=
    ⟨[],[],parts,.nil _⟩
  refine ⟨_,q,segment,⟨⟨prior.advance segment,?_,?_⟩,pc,sp,args⟩,stable,work,state⟩
  · exact SameBytes.refl _ (OnMessagePacket.saves_inside v).1
  · have setupFrame := OnMessagePacket.RISCV64.frame_fixed (setup plat.entry).2
    apply Eq.trans _ setupFrame
    simp (disch := decide) only [entryState,fixedRegs,readStateState,workState,advance_other]

theorem exit_segment {q : Pointers}
    (v : l.Valid d) (arch : l.isa = .riscv64) (host : Host c i)
    (x : Progress c i (plan (MessageDecrypt.RISCV64.handshakeAddress linked) l initial).exit s)
    (pos : Positioned (MessageDecrypt.RISCV64.handshakeAddress linked) l q (resumeSite .dispatch) s) :
    ∃ t, Segment c i (plan (MessageDecrypt.RISCV64.handshakeAddress linked) l initial).exit s t ∧ t.mem = s.mem ∧
      OnPing.RISCV64.Returned initial t := by
  have plat := host.platform
  obtain ⟨t,path,frame,mem,pc,_,sp,saved⟩ :=
    leave_handshake v arch plat.origin plat.entry plat.distinct pos.pc pos.sp x.saves
      (plat.exit s x.visit pos.pc)
  exact ⟨t,native_segment path (.same mem (NodeAdd.RISCV64.bucket_kept frame.stable.1)),mem,pc,sp,saved,
    (OnMessagePacket.RISCV64.frame_fixed frame).trans x.fixed⟩

end Discv5.OnHandshake.RISCV64
