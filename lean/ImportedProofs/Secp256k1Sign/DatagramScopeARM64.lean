import ImportedProofs.Secp256k1Sign.DatagramTwinARM64
import ImportedProofs.Secp256k1Sign.InitScopeARM64

namespace Discv5.OnDatagram.ARM64

open Arm64 Crypto.ARM64.Imported
open Crypto.HMACSHA256.ARM64 (decodedEvents decodedEvents_append frameEnterEvents frameReturnEvents)
open Discv5.RecordBuild.Change (covers)
open Discv5.RecordBuild.ARM64 (Covered covered_add covered_self Allowed observation EventsSafe)
open Discv5.RecordChange.ARM64 (linear leave_events skip_events Protected protect)
open Discv5.Init.ARM64 (frame_enter frame_return savedTrace restoreTrace)
open private stackEvents pairAccesses from ImportedProofs.Secp256k1Sign.InitSpanARM64
open Crypto.Baseline (BorrowScope)

set_option maxHeartbeats 5400000
set_option maxRecDepth 52000

variable {l : LinkLayout} {s t : State} {b : Buffers} {scope : BorrowScope}

structure FrameRights (scope : BorrowScope) (s : State) (b : Buffers) : Prop where
  text : covers scope.protected s.pc extent
  stack : covers scope.exclusive (s.sp-96) 96
  work : covers scope.exclusive b.scratch 65536
  event : covers scope.protected b.event 56

def inRange (s : State) (b : Buffers) (d : DataAccess) :=
  Covered (s.sp-96) 96 d.address d.bytes ∨ Covered b.scratch 65536 d.address d.bytes ∨
    d.write = false ∧ Covered b.event 56 d.address d.bytes

def contained (s : State) (b : Buffers) (tr : List InstructionObservation) :=
  ∀ e ∈ tr, Covered s.pc extent e.pc 4 ∧ ∀ d ∈ e.accesses, inRange s b d

theorem FrameRights.byte {d : DataAccess} (h : FrameRights scope s b) (ok : inRange s b d)
    (j : Nat) (small : j < d.bytes) :
    scope.protected (d.address + BitVec.ofNat 64 j) ∧
    (d.write = true → scope.exclusive (d.address + BitVec.ofNat 64 j)) := by
  rcases ok with frame | data | ⟨read,event⟩
  · obtain ⟨k,fit,eq⟩ := frame.byte j small
    rw [eq]
    exact ⟨.inr (h.stack k fit),fun _ => h.stack k fit⟩
  · obtain ⟨k,fit,eq⟩ := data.byte j small
    rw [eq]
    exact ⟨.inr (h.work k fit),fun _ => h.work k fit⟩
  · obtain ⟨k,fit,eq⟩ := event.byte j small
    rw [eq]
    exact ⟨h.event k fit,fun write => by simp [read] at write⟩

theorem FrameRights.protected {tr} (h : FrameRights scope s b)
    (inside : contained s b tr) : Protected scope (tr.map observedAccessEvent) := by
  apply protect
  apply EventsSafe.allowed
  intro e hit
  obtain ⟨pc,data⟩ := inside e hit
  refine ⟨?_,?_,fun _ no => no,fun _ no => no⟩
  · rintro _ (⟨j,fit,rfl⟩ | ⟨d,mem,_,j,fit,rfl⟩)
    · obtain ⟨k,small,eq⟩ := pc.byte j fit
      exact eq.symm ▸ h.text k small
    · exact (h.byte (data d mem) j fit).1
  · rintro _ ⟨d,mem,write,j,fit,rfl⟩
    exact (h.byte (data d mem) j fit).2 write

def Addresses (s : State) (b : Buffers) (t : State) : Block → Prop
  | .entry => t.sp = s.sp
  | .exit => t.sp = s.sp-96
  | .family | .clear | .decode | .message => incoming t = b.scratch
  | .packet => incoming t = b.scratch ∧ eventLen t = b.event+48
  | _ => True

theorem AtSite.inside {part : Block} {sp : Word} (h : AtSite s.pc sp part t)
    (l : LinkLayout) (addr : Addresses s b t part) :
    contained s b (decodedEvents (block l part) t) := by
  have pc := h.pc
  have ok := h.access
  cases part <;> simp only [offset,Addresses,BlockAccess] at pc ok addr
  case entry =>
    rw [prepare_events l ok,pc,addr]
    simp (config := {decide := true}) [frame_enter,savedTrace,stackEvents,pairAccesses,
      contained,inRange,extent,observation,covered_add,covered_self,BitVec.add_assoc]
  case exit =>
    rw [exit_decoded,leave_events t ok.1 ok.2,pc,addr]
    simp (config := {decide := true}) [frame_return,restoreTrace,stackEvents,pairAccesses,
      contained,inRange,extent,covered_add,covered_self,BitVec.add_assoc]
  case call e =>
    rw [call_events l e s.pc t pc,pc]
    cases e <;> simp (config := {decide := true}) [contained,extent,observation,covered_add,site]
  case' family => rw [family_decoded,family_events t s.pc pc ok,pc,addr]
  case' clear => rw [clear_decoded,clear_events t ok.1 ok.2,pc,addr]
  case' packet => rw [packet_decoded,packet_events t ok,pc,addr.1,addr.2]
  case' decode => rw [decode_decoded,decode_events t ok,pc,addr]
  case' status => rw [status_events l t s.pc pc,pc]
  case' message =>
    have a := reset_effect t ok
    rw [message_decoded,decodedEvents_append,reset_events t ok,flag_events,a.1,pc,addr]
  case' challenge => rw [challenge_decoded,flag_events,pc]
  case' afterMessage =>
    change contained s b (decodedEvents [.b 24] t)
    rw [skip_events,pc]
  case' afterChallenge =>
    change contained s b (decodedEvents [.b 8] t)
    rw [skip_events,pc]
  all_goals simp (config := {decide := true}) [contained,inRange,linear,observation,
    extent,covered_add,BitVec.add_assoc]

end Discv5.OnDatagram.ARM64
