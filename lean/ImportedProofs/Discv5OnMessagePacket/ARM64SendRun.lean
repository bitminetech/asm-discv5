import ImportedProofs.Discv5OnMessagePacket.ARM64Post
import Equal.Discv5SendWhoareyouARM64

namespace Discv5.SendWhoareyou.ARM64

open Arm64
open Crypto.Baseline (Region)
open Crypto.ARM64.Imported (InstructionObservation runDecoded codeLoaded_iff loaded_fetch_of_fetch fetchMem_some_canExec)
open Crypto.AES128CTR.ARM64 (CtrRoutine CtrLiteralsLoaded CtrCodeLoaded literalProgram)
open Crypto.Poly1305.ARM64 (Replay)
open Discv5.Copy.ARM64 (Within)
open Discv5.Reseed.ARM64 (codeLoaded_through_cells)

open OnMessagePacket (Recorded QueueData QueueBounds stack_slice challenge_slot workArea work_area
  queue_shape field_alignment)
open OnMessagePacket.ARM64 (Arguments reply_args reply_loan)
open SendMessage (Layout disjoint_flip)

set_option maxRecDepth 32000
set_option maxHeartbeats 2200000

open OnMessagePacket (ReplyResult)
open Crypto.Baseline Crypto.ARM64.Imported Crypto.AES128CTR.ARM64

theorem packet_send {s : State} {copy ctr send : Address} {calls : CallWords}
    {l : Layout} {i : OnMessagePacket.Input} {c : Challenge} {j : Nat} {d : SendMessage.Input}
    (valid : l.Valid d) (arch : l.isa = .arm64) (hj : j < 32)
    (args : Arguments l.scratch.base (OnMessagePacket.challengeSlot l j).base s .send)
    (data : QueueData l i s.mem) (bounds : QueueBounds l i)
    (record : Recorded s.mem.read8 (OnMessagePacket.challengeSlot l j).base c)
    (live : s.status = .Running)
    (ptr : s.sp = l.sp - 96#64) (aligned : s.sp.toNat % 16 = 0)
    (host : PacketHost l s copy ctr send calls) :
    Entry s copy ctr send calls c i.capacity ∧
    ∃ t es, Serial s t copy ctr send calls es ∧ es.length ≤ stepBound ∧
      SavedABI s t ∧ RegisterFrame platformReserved s t ∧
      (∀ q, t.mem.perm q = s.mem.perm q) ∧
      (∀ (env : BorrowEnvironment (scope s copy ctr send calls) (fun _ => True)) out events,
        Interleaved (LinkedImages s copy ctr send calls) env 0 s events out →
        ∀ event ∈ events, CallAccess (scope s copy ctr send calls) (observedAccessEvent event)) ∧
      disclosureFrame s t c ∧ ReplyResult l i c s.mem t.mem := by
  obtain ⟨entry,cap,used⟩ := packet_entry valid arch hj args data bounds record live ptr aligned host
  obtain ⟨t,es,run,limit,_⟩ :=
    ARM64.discv5_send_whoareyou.equal.termination s copy ctr send calls c i.capacity entry
  have result := ARM64.discv5_send_whoareyou.equal.reference
    s t copy ctr send calls c i.capacity es entry run
  obtain ⟨abi,regs⟩ := ARM64.discv5_send_whoareyou.equal.abi
    s t copy ctr send calls c i.capacity es entry run
  obtain ⟨perm,safe⟩ := ARM64.discv5_send_whoareyou.equal.memorySafety
    s t copy ctr send calls c i.capacity es entry run
  have frame := ARM64.discv5_send_whoareyou.equal.disclosure s t copy ctr send calls c i.capacity es entry run
  obtain ⟨_,area⟩ := stack_slice valid s.sp 96 1520 (by
    simp [Layout.depth,Layout.own,Layout.frame,Layout.linkBytes,PacketEncode.Frame.linkSize,
      PacketEncode.Frame.depth,arch]) ptr
  exact ⟨entry,t,es,run,limit,abi,regs,perm,safe,frame,
    reply_result valid args data cap used area result⟩

end Discv5.SendWhoareyou.ARM64
