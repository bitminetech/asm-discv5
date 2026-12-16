import ImportedProofs.Discv5SendMessage.Release
import ImportedProofs.Discv5SendMessage.X86_64Budget
import ImportedProofs.Discv5SendMessage.X86_64Public
import ImportedProofs.Discv5SendMessage.X86_64ImageFrame

namespace Discv5.SendMessage.X86_64
open X86
open Crypto.X86_64 (byteView byteView_read64)
open Discv5.Baseline
open PacketEncode (SameBytes)
open Discv5.NodeAdd.X86_64 (continuation)

set_option maxRecDepth 26000
set_option maxHeartbeats 1600000

variable {l : Layout} {i : Input} {s : Cpu} {j : Nat} {code : Address → Prop}
open Discv5.NodeAdd.X86_64 (Access)

open Crypto.Baseline (CallAccess DataRace)

structure Links : Prop where
  random : Equal Discv5.Random.X86_64.requirements
  copy : Equal Discv5.Copy.X86_64.requirements
  find : Equal Discv5.SessionFind.X86_64.requirements
  store : Equal Discv5.StoreBE.X86_64.requirements
  encode : Equal Discv5.PacketEncode.X86_64.requirements
  send : Equal Discv5.SendPacket.X86_64.requirements
  targets : ∀ k : Site, callSiteMatches k = true

theorem links : Links :=
  ⟨X86_64.discv5_random.equal,X86_64.discv5_copy.equal,X86_64.discv5_session_find.equal,
   X86_64.discv5_store_be.equal,X86_64.discv5_packet_encode.equal,X86_64.discv5_send_packet.equal,
   every_call_site_exact⟩

structure Protected (c : Context l i code) (initial : Cpu) (es : List Event) : Prop where
  actual : Recorded c initial (labels initial.rip l initial i) es
  inside : ∀ e, Wrapper es e → Authorized l (callerCode initial).Contains e
  mapped : Accessible c initial es
  children : Grants l i c.bind.auth.readable c.bind.auth.writable
  packet : ∀ {e}, CallAccess (PacketEncode.packetScope (l.encoder (selected i) 0) l.frame (encoderLoan l code)) e →
    CallAccess (scope l code) e
  stack : Within l.frame.stack l.stack
  limit : l.depth = 4048

structure RaceFree (c : Context l i code) (initial t : Cpu) (es : List Event) : Prop where
  text : ∀ q, code q → (byteView t.mem).read8 q = (byteView initial.mem).read8 q
  children : ∀ read write, Compatible l code read write →
    Grants l i (fun a => ¬read a) (fun a => ¬write a)
  wrapper : ∀ read write, Compatible l code read write →
    ∀ e, Wrapper es e → Fetches e (fun a => ¬ write a) ∧
      Covers (fun a => ¬ write a) e.read ∧ Covers (fun a => ¬ read a ∧ ¬ write a) e.write
  packet : ∀ {e}, CallAccess (PacketEncode.packetScope (l.encoder (selected i) 0) l.frame (encoderLoan l code)) e →
    ∀ n s, ¬DataRace e (c.peer.event n s)

variable {initial t : Cpu} {es : List Event} {c : Context l i code}

theorem protection (g : Interface c initial) (run : Execution c initial es t) :
    Protected c initial es := by
  have v := g.call.origin.v
  refine ⟨(correct g.call run).1,wrapper_safe g.call run,accessible g run,
    grants v g.rights,encoder_access g,Layout.frame_stack v,?_⟩
  rw [Layout.depth_exact,g.call.origin.a]

theorem race_free (g : Interface c initial) (run : Execution c initial es t) :
    RaceFree c initial t es :=
  ⟨code_unchanged g.call run,fun _ _ peer => isolated g.call.origin.v peer,
    fun _ _ peer => wrapper_private g.call run peer,no_race g⟩

end Discv5.SendMessage.X86_64
