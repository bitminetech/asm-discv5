import ImportedProofs.Discv5SendMessage.Release
import ImportedProofs.Discv5SendMessage.RISCV64Budget
import ImportedProofs.Discv5SendMessage.RISCV64Public
import ImportedProofs.Discv5SendMessage.RISCV64ImageFrame

namespace Discv5.SendMessage.RISCV64
open LeanRV64D LeanRV64D.Functions
open Discv5.RISCV64.LinuxRAM
open Discv5.Bucket.RISCV64 (Placement view)
open Discv5.LogDistance.RISCV64 (Machine)
open Discv5.PacketEncode.RISCV64 (ramView view_word)
open Discv5.Baseline
open PacketEncode (SameBytes)
open Sail.ConcurrencyInterfaceV1
open Discv5.RISCV64.LinkedFetch
open Discv5.NodeAdd.RISCV64 (Kept branchState)
open Discv5.Bucket.RISCV64 (advanceData stackPointer)
open Discv5.LogDistance.RISCV64 (link)

set_option maxRecDepth 26000
set_option maxHeartbeats 1600000

variable {l : Layout} {i : Input} {p : Placement} {s : Machine} {j : Nat} {code : Address → Prop}
open Discv5.Bucket.RISCV64 (stack pushState OrdinaryWordWrite Access)

open Crypto.Baseline (CallAccess DataRace)

structure Links : Prop where
  random : Equal Discv5.Random.RISCV64.requirements
  copy : Equal Discv5.Copy.RISCV64.requirements
  find : Equal Discv5.SessionFind.RISCV64.requirements
  store : Equal Discv5.StoreBE.RISCV64.requirements
  encode : Equal Discv5.PacketEncode.RISCV64.requirements
  send : Equal Discv5.SendPacket.RISCV64.requirements
  targets : ∀ {k : Discv5.LogDistance.RISCV64.Site}, k ∈ sites → callSiteMatches k = true

theorem links : Links :=
  ⟨RISCV64.discv5_random.equal,RISCV64.discv5_copy.equal,RISCV64.discv5_session_find.equal,
   RISCV64.discv5_store_be.equal,RISCV64.discv5_packet_encode.equal,RISCV64.discv5_send_packet.equal,
   every_call_site_exact⟩

structure Protected (c : Context p l i code) (initial : Machine) (es : List Event) : Prop where
  actual : Recorded c initial (labels c.base l initial i) es
  inside : ∀ e, Wrapper es e → Authorized l (callerCode c.base).Contains e
  mapped : Accessible c initial es
  children : Grants l i p.readable p.writable
  packet : ∀ {e}, CallAccess (PacketEncode.packetScope (l.encoder (selected i) 0) l.frame (encoderLoan l code)) e →
    CallAccess (scope l code) e
  stack : Within l.frame.stack l.stack
  limit : l.depth = 4176

structure RaceFree (c : Context p l i code) (initial t : Machine) (es : List Event) : Prop where
  text : ∀ q, code q → (ramView p t).read8 q = (ramView p initial).read8 q
  children : ∀ read write, Compatible l code read write →
    Grants l i (fun a => ¬read a) (fun a => ¬write a)
  wrapper : ∀ read write, Compatible l code read write →
    ∀ e, Wrapper es e → Fetches e (fun a => ¬ write a) ∧
      Covers (fun a => ¬ write a) e.read ∧ Covers (fun a => ¬ read a ∧ ¬ write a) e.write
  packet : ∀ {n e}, c.peer n = some e →
    ∀ a, (scope l code).protected a → p.physical a ≠ e.physical

variable {initial t : Machine} {es : List Event} {c : Context p l i code}

theorem protection (g : Interface c initial) (run : Execution c initial es t) :
    Protected c initial es := by
  have v := g.call.origin.v
  refine ⟨(correct g.call run).1,wrapper_safe g.call run,accessible g run,
    grants v g.rights,encoder_access g,Layout.frame_stack v,?_⟩
  rw [Layout.depth_exact,g.call.origin.a]

theorem race_free (g : Interface c initial) (run : Execution c initial es t) :
    RaceFree c initial t es :=
  ⟨code_unchanged g.call run,fun _ _ peer => isolated g.call.origin.v peer,
    fun _ _ peer => wrapper_private g.call run peer,no_alias g⟩

end Discv5.SendMessage.RISCV64
