import ImportedProofs.Discv5SendMessage.Release
import ImportedProofs.Discv5SendMessage.ARM64Budget
import ImportedProofs.Discv5SendMessage.ARM64Public
import ImportedProofs.Discv5SendMessage.ARM64ImageFrame

namespace Discv5.SendMessage.ARM64
open Arm64
open Discv5.Baseline
open PacketEncode (SameBytes)
open Discv5.Bucket.ARM64 (continuation)

set_option maxRecDepth 26000
set_option maxHeartbeats 1600000

variable {l : Layout} {i : Input} {s : State} {j : Nat} {code : Address → Prop}
open Discv5.Bucket.ARM64 (pushed stack Access)

open Crypto.Baseline (CallAccess DataRace)

structure Links : Prop where
  random : Equal Discv5.Random.ARM64.requirements
  copy : Equal Discv5.Copy.ARM64.requirements
  find : Equal Discv5.SessionFind.ARM64.requirements
  store : Equal Discv5.StoreBE.ARM64.requirements
  encode : Equal Discv5.PacketEncode.ARM64.requirements
  send : Equal Discv5.SendPacket.ARM64.requirements
  targets : ∀ k : Site, linkedCall k = true

theorem links : Links :=
  ⟨ARM64.discv5_random.equal,ARM64.discv5_copy.equal,ARM64.discv5_session_find.equal,
   ARM64.discv5_store_be.equal,ARM64.discv5_packet_encode.equal,ARM64.discv5_send_packet.equal,
   every_call_linked⟩

structure Protected (c : Context l i code) (initial : State) (es : List Event) : Prop where
  actual : Recorded c initial (labels initial.pc l initial i) es
  inside : ∀ e, Wrapper es e → Authorized l (callerCode initial).Contains e
  mapped : Accessible c initial es
  children : Grants l i (fun q => initial.mem.canRead q 1 = true)
    (fun q => initial.mem.canWrite q 1 = true)
  packet : ∀ {e}, CallAccess (PacketEncode.packetScope (l.encoder (selected i) 0) l.frame (encoderLoan l code)) e →
    CallAccess (scope l code) e
  stack : Within l.frame.stack l.stack
  limit : l.depth = 4080

structure RaceFree (c : Context l i code) (initial t : State) (es : List Event) : Prop where
  text : ∀ q, code q → t.mem.read8 q = initial.mem.read8 q
  children : ∀ read write, Compatible l code read write →
    Grants l i (fun a => ¬read a) (fun a => ¬write a)
  wrapper : ∀ read write, Compatible l code read write →
    ∀ e, Wrapper es e → Fetches e (fun a => ¬ write a) ∧
      Covers (fun a => ¬ write a) e.read ∧ Covers (fun a => ¬ read a ∧ ¬ write a) e.write
  packet : ∀ {e}, CallAccess (PacketEncode.packetScope (l.encoder (selected i) 0) l.frame (encoderLoan l code)) e →
    ∀ n s, ¬DataRace e (c.peer.event n s)

variable {initial t : State} {es : List Event} {c : Context l i code}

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

end Discv5.SendMessage.ARM64
