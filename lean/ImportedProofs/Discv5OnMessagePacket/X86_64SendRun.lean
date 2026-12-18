import ImportedProofs.Discv5OnMessagePacket.X86_64Post
import Equal.Discv5SendWhoareyouX86_64

namespace Discv5.SendWhoareyou.X86_64

open X86 Crypto.Baseline Crypto.X86_64 Crypto.AES128CTR.X86_64
open Crypto.ARM64.Imported (caller_region_contains_offset)
open Crypto.Poly1305.X86_64 (Readable Writable)

open OnMessagePacket (Recorded QueueData QueueBounds stack_slice challenge_slot workArea work_area
  queue_shape field_alignment)
open OnMessagePacket.X86_64 (Arguments reply_args reply_loan)
open SendMessage (Layout disjoint_flip)

set_option maxRecDepth 32000
set_option maxHeartbeats 2200000

open OnMessagePacket (ReplyResult)


theorem packet_send {program : Program} {a : Authority} {s : Cpu}
    {l : Layout} {i : OnMessagePacket.Input} {c : Challenge} {j : Nat} {d : SendMessage.Input}
    (valid : l.Valid d) (arch : l.isa = .x86_64) (hj : j < 32)
    (args : Arguments l.scratch.base (OnMessagePacket.challengeSlot l j).base s .send)
    (data : QueueData l i (byteView s.mem)) (bounds : QueueBounds l i)
    (record : Recorded (byteView s.mem).read8 (OnMessagePacket.challengeSlot l j).base c)
    (pc : s.rip = program.base) (live : s.ms = none) (forward : s.flags.df = false)
    (ptr : s.regs.rsp = l.sp - 64#64) (aligned : s.regs.rsp.toNat % 16 = 8)
    (links : LinkedTexts program)
    (host : PacketHost l program a s i.capacity) :
    Entry program a i.capacity s c ∧
    ∃ t es, Serial program i.capacity s t es ∧ es.length ≤ bound ∧ Returned s t ∧
      (∀ e ∈ es, CallAccess (program.scope s i.capacity) e.accesses) ∧
      (∀ q, ¬(program.scope s i.capacity).exclusive q → t.mem.read q = s.mem.read q) ∧
      ReplyResult l i c (byteView s.mem) (byteView t.mem) := by
  obtain ⟨entry,cap,used⟩ := packet_entry valid arch hj args data bounds record pc live forward ptr aligned host
  obtain ⟨t,es,run,limit,_⟩ :=
    X86_64.discv5_send_whoareyou.equal.termination program a i.capacity s c links entry
  have result := X86_64.discv5_send_whoareyou.equal.reference
    program a i.capacity s t c es links entry run
  have abi := X86_64.discv5_send_whoareyou.equal.abi
    program a i.capacity s t c es links entry run
  have safe := (X86_64.discv5_send_whoareyou.equal.memorySafety program a i.capacity s c links entry
    (noPeers (program.scope s i.capacity)) t es run).1
  have frame := (X86_64.discv5_send_whoareyou.equal.disclosure program a i.capacity s t c es links entry run).2
  exact ⟨entry,t,es,run,limit,abi,safe,frame,reply_result valid args data bounds cap used result⟩

end Discv5.SendWhoareyou.X86_64
